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

def take081_0 (w : W) : W := fun i => match i.val with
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

def take081_1 (w : W) : W := fun i => match i.val with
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

def take081_2 (w : W) : W := fun i => match i.val with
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

def take081_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take081_4 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 8 + w 12)))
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
  | 11 => 0
  | _ => w 12

def take081_5 (w : W) : W := fun i => match i.val with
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

def take081_6 (w : W) : W := fun i => match i.val with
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
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | _ => w 12

def take081_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take081_8 (w : W) : W := fun i => match i.val with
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

def take081_9 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))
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
  | _ => w 12

theorem cell081 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h36 : 0 ≤ cut76 w)
    (h37 : 0 ≤ cut77 w)
    (h38 : 0 ≤ (-(cut78 w)))
    (h39 : 0 ≤ (-(cut79 w)))
    (h40 : 0 ≤ (-(cut80 w)))
    (h41 : 0 ≤ (-(cut81 w)))
    (h42 : 0 ≤ (-(cut82 w))) : Good w := by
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
      0 ≤ cut77 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut80 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have cap0 : ∀ i, 0 ≤ take081_0 w i ∧ take081_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take081_0 w) = mass w / 2 := by
    norm_num [mass, take081_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut80 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut77 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have cap1 : ∀ i, 0 ≤ take081_1 w i ∧ take081_1 w i ≤ w i := by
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
  have mass1 : mass (take081_1 w) = mass w / 2 := by
    norm_num [mass, take081_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have cap2 : ∀ i, 0 ≤ take081_2 w i ∧ take081_2 w i ≤ w i := by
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
  have mass2 : mass (take081_2 w) = mass w / 2 := by
    norm_num [mass, take081_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut76 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have cap3 : ∀ i, 0 ≤ take081_3 w i ∧ take081_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take081_3 w) = mass w / 2 := by
    norm_num [mass, take081_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut76 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have cap4 : ∀ i, 0 ≤ take081_4 w i ∧ take081_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take081_4 w) = mass w / 2 := by
    norm_num [mass, take081_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have cap5 : ∀ i, 0 ≤ take081_5 w i ∧ take081_5 w i ≤ w i := by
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
  have mass5 : mass (take081_5 w) = mass w / 2 := by
    norm_num [mass, take081_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut81 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut77 w + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have cap6 : ∀ i, 0 ≤ take081_6 w i ∧ take081_6 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take081_6 w) = mass w / 2 := by
    norm_num [mass, take081_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut82 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have hi7 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have cap7 : ∀ i, 0 ≤ take081_7 w i ∧ take081_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take081_7 w) = mass w / 2 := by
    norm_num [mass, take081_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut82 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have hi8 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ cut77 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have cap8 : ∀ i, 0 ≤ take081_8 w i ∧ take081_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take081_8 w) = mass w / 2 := by
    norm_num [mass, take081_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut78 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have hi9 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ cut77 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82] ; ring
  have cap9 : ∀ i, 0 ≤ take081_9 w i ∧ take081_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take081_9 w) = mass w / 2 := by
    norm_num [mass, take081_9] ; ring
  have square0 : 0 ≤ (93 / 1000000 : ℝ) * (((((3 * (w 0) + (3 * (w 1) + (-2) * (w 2))) + ((-3) * (w 3) + (w 4 + (-(w 5))))) + (((-4) * (w 6) + (7 * (w 7) + 8 * (w 8))) + (((-(w 9)) + 5 * (w 10)) + ((-3) * (w 11) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (3703 / 5000000 : ℝ) * (((((w 0 + ((-2) * (w 1) + 3 * (w 2))) + (3 * (w 3) + (w 4 + 2 * (w 5)))) + (((-2) * (w 6) + (2 * (w 7) + w 8)) + (((-6) * (w 9) + 4 * (w 10)) + (w 11 + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (32367 / 5000000 : ℝ) * (((((w 0 + w 1) + ((-2) * (w 2) + (-2) * (w 3))) + (((-(w 6)) + w 8) + (3 * (w 9) + (-(w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (129 / 1000000 : ℝ) * (((((5 * (w 0) + (-8) * (w 1)) + (2 * (w 2) + (2 * (w 4) + (-3) * (w 5)))) + ((w 6 + (2 * (w 8) + w 9)) + (2 * (w 10) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (23989 / 10000000 : ℝ) * (((((3 * (w 0) + ((-6) * (w 1) + 2 * (w 2))) + (w 3 + (3 * (w 4) + (-(w 5))))) + ((w 6 + (2 * (w 7) + (-(w 8)))) + (((-4) * (w 9) + 6 * (w 10)) + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (573 / 5000000 : ℝ) * (((((w 0 + (2 * (w 1) + (-2) * (w 2))) + (w 4 + (4 * (w 5) + (-8) * (w 6)))) + ((5 * (w 7) + (8 * (w 8) + (-2) * (w 9))) + (4 * (w 10) + ((-2) * (w 11) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (41 / 2500000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + (-2) * (w 2))) + ((-(w 3)) + (2 * (w 4) + 2 * (w 5)))) + (((-4) * (w 6) + ((-6) * (w 7) + (-(w 8)))) + ((6 * (w 9) + (-(w 10))) + (w 11 + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (1239 / 5000000 : ℝ) * (((((2 * (w 0) + ((-6) * (w 1) + w 2)) + (w 3 + (3 * (w 4) + 4 * (w 5)))) + (((-(w 6)) + (w 7 + 2 * (w 8))) + (((-5) * (w 9) + (-(w 10))) + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (551 / 10000000 : ℝ) * (((((2 * (w 0) + ((-3) * (w 1) + 3 * (w 2))) + ((-2) * (w 4) + ((-4) * (w 5) + 3 * (w 6)))) + ((6 * (w 7) + (3 * (w 8) + (-2) * (w 9))) + (3 * (w 10) + ((-(w 11)) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (3961 / 10000000 : ℝ) * (((((4 * (w 0) + ((-8) * (w 1) + (-(w 2)))) + ((-2) * (w 3) + (6 * (w 4) + 3 * (w 6)))) + (((-(w 7)) + (3 * (w 8) + (-2) * (w 9))) + ((-3) * (w 10) + ((-6) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (3351 / 5000000 : ℝ) * (((((w 0 + ((-6) * (w 1) + 3 * (w 2))) + (w 3 + (3 * (w 4) + (-(w 5))))) + ((3 * (w 6) + (6 * (w 7) + 4 * (w 8))) + ((-8) * (w 9) + (3 * (w 10) + (-4) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (7073 / 10000000 : ℝ) * (((((4 * (w 1) + ((-3) * (w 2) + (-(w 3)))) + (3 * (w 4) + (2 * (w 5) + (-6) * (w 6)))) + ((4 * (w 7) + (2 * (w 8) + w 9)) + (8 * (w 10) + ((-(w 11)) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (1119 / 5000000 : ℝ) * (((((3 * (w 0) + 4 * (w 1)) + ((-2) * (w 2) + ((-5) * (w 3) + w 4))) + (((-2) * (w 5) + ((-2) * (w 6) + (-6) * (w 7))) + ((-(w 8)) + (8 * (w 9) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (4739 / 5000000 : ℝ) * (((((3 * (w 0) + ((-(w 1)) + (-3) * (w 2))) + ((-3) * (w 3) + (4 * (w 4) + 2 * (w 5)))) + (((-3) * (w 6) + (3 * (w 7) + 6 * (w 8))) + ((-(w 9)) + (5 * (w 10) + (-5) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square14 : 0 ≤ (5501 / 10000000 : ℝ) * (((((8 * (w 1) + (-6) * (w 2)) + ((-7) * (w 3) + ((-(w 4)) + (-(w 5))))) + (((-2) * (w 6) + (w 8 + 8 * (w 9))) + ((-3) * (w 10) + (3 * (w 11) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square15 : 0 ≤ (413 / 2000000 : ℝ) * (((((4 * (w 1) + (-3) * (w 2)) + ((-3) * (w 3) + ((-(w 4)) + (-(w 5))))) + (((-(w 6)) + (w 8 + 4 * (w 9))) + ((-(w 10)) + (w 11 + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square16 : 0 ≤ (2509 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + (-(w 2)))) + ((-2) * (w 3) + (2 * (w 4) + (-(w 5))))) + ((3 * (w 6) + (6 * (w 7) + 3 * (w 8))) + (((-(w 9)) + w 10) + ((-(w 11)) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square17 : 0 ≤ (4293 / 10000000 : ℝ) * (((((5 * (w 0) + ((-3) * (w 1) + (-4) * (w 2))) + ((-6) * (w 3) + ((-2) * (w 4) + (-4) * (w 5)))) + ((8 * (w 6) + ((-4) * (w 7) + 2 * (w 8))) + ((-5) * (w 10) + ((-2) * (w 11) + 7 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((319739 / 5000000 : ℝ) * (energy (take081_0 w)) + (552897 / 10000000 : ℝ) * (energy (take081_1 w))) + ((2585333 / 10000000 : ℝ) * (energy (take081_2 w)) + ((10802 / 78125 : ℝ) * (energy (take081_3 w)) + (43387 / 10000000 : ℝ) * (energy (take081_4 w))))) + (((680517 / 5000000 : ℝ) * (energy (take081_5 w)) + (159133 / 2500000 : ℝ) * (energy (take081_6 w))) + ((307219 / 10000000 : ℝ) * (energy (take081_7 w)) + ((900259 / 5000000 : ℝ) * (energy (take081_8 w)) + (345473 / 5000000 : ℝ) * (energy (take081_9 w)))))) := by
    calc
      0 ≤ ((((((((1508 / 78125 : ℝ) * ((w 4) * (f2 w)) + (24833 / 1000000 : ℝ) * ((w 4) * (f7 w))) + ((136247 / 10000000 : ℝ) * ((w 4) * (cut76 w)) + ((155631 / 1250000 : ℝ) * ((w 10) * (f19 w)) + (209311 / 5000000 : ℝ) * ((f0 w) * (f20 w))))) + (((1387749 / 10000000 : ℝ) * ((f0 w) * ((-(cut82 w)))) + (621961 / 10000000 : ℝ) * ((f1 w) * (f7 w))) + ((259361 / 5000000 : ℝ) * ((f1 w) * (f13 w)) + ((220337 / 1000000 : ℝ) * ((f1 w) * (f14 w)) + (1334177 / 10000000 : ℝ) * ((f1 w) * (f20 w)))))) + ((((2503713 / 10000000 : ℝ) * ((f1 w) * (cut76 w)) + (612443 / 10000000 : ℝ) * ((f2 w) * (f2 w))) + ((437399 / 5000000 : ℝ) * ((f2 w) * (f3 w)) + ((411483 / 2000000 : ℝ) * ((f2 w) * (f4 w)) + (796671 / 10000000 : ℝ) * ((f2 w) * (f6 w))))) + (((231771 / 1250000 : ℝ) * ((f2 w) * (f10 w)) + ((1619423 / 10000000 : ℝ) * ((f2 w) * (f12 w)) + (35223 / 312500 : ℝ) * ((f2 w) * ((-(cut0 w)))))) + ((81759 / 2500000 : ℝ) * ((f2 w) * ((-(cut45 w)))) + ((594887 / 10000000 : ℝ) * ((f2 w) * (cut77 w)) + (58209 / 10000000 : ℝ) * ((f4 w) * (f13 w))))))) + (((((63761 / 5000000 : ℝ) * ((f4 w) * (f19 w)) + (1074 / 78125 : ℝ) * ((f4 w) * (f20 w))) + ((284719 / 10000000 : ℝ) * ((f4 w) * ((-(cut45 w)))) + ((312137 / 10000000 : ℝ) * ((f4 w) * (cut76 w)) + (1066269 / 5000000 : ℝ) * ((f4 w) * ((-(cut78 w))))))) + (((59757 / 1000000 : ℝ) * ((f5 w) * (f19 w)) + ((630407 / 5000000 : ℝ) * ((f5 w) * (f20 w)) + (7623 / 500000 : ℝ) * ((f5 w) * ((-(cut45 w)))))) + ((718137 / 10000000 : ℝ) * ((f5 w) * ((-(cut78 w)))) + ((691291 / 10000000 : ℝ) * ((f6 w) * (f7 w)) + (64693 / 2000000 : ℝ) * ((f6 w) * (f8 w)))))) + ((((380487 / 10000000 : ℝ) * ((f6 w) * (f9 w)) + (29477 / 500000 : ℝ) * ((f6 w) * (f16 w))) + ((303003 / 5000000 : ℝ) * ((f6 w) * (cut76 w)) + ((298411 / 10000000 : ℝ) * ((f6 w) * (cut77 w)) + (86931 / 10000000 : ℝ) * ((f7 w) * (f19 w))))) + (((147447 / 5000000 : ℝ) * ((f8 w) * (f12 w)) + ((71767 / 2000000 : ℝ) * ((f8 w) * (f14 w)) + (954441 / 5000000 : ℝ) * ((f8 w) * ((-(cut45 w)))))) + ((2006007 / 10000000 : ℝ) * ((f8 w) * (cut76 w)) + ((325527 / 10000000 : ℝ) * ((f9 w) * (cut76 w)) + (11881 / 80000 : ℝ) * ((f10 w) * (f14 w)))))))) + ((((((430567 / 2500000 : ℝ) * ((f10 w) * (cut76 w)) + (179561 / 5000000 : ℝ) * ((f10 w) * ((-(cut78 w))))) + ((135283 / 10000000 : ℝ) * ((f12 w) * (f15 w)) + ((144169 / 10000000 : ℝ) * ((f12 w) * (f17 w)) + (193827 / 5000000 : ℝ) * ((f12 w) * (f19 w))))) + (((601639 / 1000000 : ℝ) * ((f13 w) * ((-(cut0 w)))) + (1527 / 156250 : ℝ) * ((f13 w) * ((-(cut79 w))))) + ((512541 / 10000000 : ℝ) * ((f13 w) * ((-(cut80 w)))) + ((74837 / 1250000 : ℝ) * ((f13 w) * ((-(cut81 w)))) + (29973 / 5000000 : ℝ) * ((f14 w) * ((-(cut81 w)))))))) + ((((30711 / 2500000 : ℝ) * ((f16 w) * ((-(cut0 w)))) + (829697 / 10000000 : ℝ) * ((f17 w) * (f19 w))) + ((13139 / 1250000 : ℝ) * ((f18 w) * ((-(cut45 w)))) + ((1323171 / 10000000 : ℝ) * ((f19 w) * ((-(cut45 w)))) + (60983 / 10000000 : ℝ) * ((f20 w) * ((-(cut0 w))))))) + (((2327 / 20000 : ℝ) * ((f20 w) * ((-(cut81 w)))) + ((174213 / 10000000 : ℝ) * (((-(cut0 w))) * ((-(cut45 w)))) + (4347877 / 10000000 : ℝ) * (((-(cut0 w))) * (cut76 w)))) + ((535113 / 10000000 : ℝ) * ((cut76 w) * (cut76 w)) + ((84343 / 10000000 : ℝ) * ((cut76 w) * ((-(cut80 w)))) + (93 / 1000000 : ℝ) * (((((3 * (w 0) + (3 * (w 1) + (-2) * (w 2))) + ((-3) * (w 3) + (w 4 + (-(w 5))))) + (((-4) * (w 6) + (7 * (w 7) + 8 * (w 8))) + (((-(w 9)) + 5 * (w 10)) + ((-3) * (w 11) + (-6) * (w 12)))))) ^ 2)))))) + (((((3703 / 5000000 : ℝ) * (((((w 0 + ((-2) * (w 1) + 3 * (w 2))) + (3 * (w 3) + (w 4 + 2 * (w 5)))) + (((-2) * (w 6) + (2 * (w 7) + w 8)) + (((-6) * (w 9) + 4 * (w 10)) + (w 11 + (-2) * (w 12)))))) ^ 2) + (32367 / 5000000 : ℝ) * (((((w 0 + w 1) + ((-2) * (w 2) + (-2) * (w 3))) + (((-(w 6)) + w 8) + (3 * (w 9) + (-(w 12)))))) ^ 2)) + ((129 / 1000000 : ℝ) * (((((5 * (w 0) + (-8) * (w 1)) + (2 * (w 2) + (2 * (w 4) + (-3) * (w 5)))) + ((w 6 + (2 * (w 8) + w 9)) + (2 * (w 10) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) + ((23989 / 10000000 : ℝ) * (((((3 * (w 0) + ((-6) * (w 1) + 2 * (w 2))) + (w 3 + (3 * (w 4) + (-(w 5))))) + ((w 6 + (2 * (w 7) + (-(w 8)))) + (((-4) * (w 9) + 6 * (w 10)) + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2) + (573 / 5000000 : ℝ) * (((((w 0 + (2 * (w 1) + (-2) * (w 2))) + (w 4 + (4 * (w 5) + (-8) * (w 6)))) + ((5 * (w 7) + (8 * (w 8) + (-2) * (w 9))) + (4 * (w 10) + ((-2) * (w 11) + (-4) * (w 12)))))) ^ 2)))) + (((41 / 2500000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + (-2) * (w 2))) + ((-(w 3)) + (2 * (w 4) + 2 * (w 5)))) + (((-4) * (w 6) + ((-6) * (w 7) + (-(w 8)))) + ((6 * (w 9) + (-(w 10))) + (w 11 + 4 * (w 12)))))) ^ 2) + ((1239 / 5000000 : ℝ) * (((((2 * (w 0) + ((-6) * (w 1) + w 2)) + (w 3 + (3 * (w 4) + 4 * (w 5)))) + (((-(w 6)) + (w 7 + 2 * (w 8))) + (((-5) * (w 9) + (-(w 10))) + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2) + (551 / 10000000 : ℝ) * (((((2 * (w 0) + ((-3) * (w 1) + 3 * (w 2))) + ((-2) * (w 4) + ((-4) * (w 5) + 3 * (w 6)))) + ((6 * (w 7) + (3 * (w 8) + (-2) * (w 9))) + (3 * (w 10) + ((-(w 11)) + (-4) * (w 12)))))) ^ 2))) + ((3961 / 10000000 : ℝ) * (((((4 * (w 0) + ((-8) * (w 1) + (-(w 2)))) + ((-2) * (w 3) + (6 * (w 4) + 3 * (w 6)))) + (((-(w 7)) + (3 * (w 8) + (-2) * (w 9))) + ((-3) * (w 10) + ((-6) * (w 11) + 8 * (w 12)))))) ^ 2) + ((3351 / 5000000 : ℝ) * (((((w 0 + ((-6) * (w 1) + 3 * (w 2))) + (w 3 + (3 * (w 4) + (-(w 5))))) + ((3 * (w 6) + (6 * (w 7) + 4 * (w 8))) + ((-8) * (w 9) + (3 * (w 10) + (-4) * (w 11)))))) ^ 2) + (7073 / 10000000 : ℝ) * (((((4 * (w 1) + ((-3) * (w 2) + (-(w 3)))) + (3 * (w 4) + (2 * (w 5) + (-6) * (w 6)))) + ((4 * (w 7) + (2 * (w 8) + w 9)) + (8 * (w 10) + ((-(w 11)) + (-5) * (w 12)))))) ^ 2))))) + ((((1119 / 5000000 : ℝ) * (((((3 * (w 0) + 4 * (w 1)) + ((-2) * (w 2) + ((-5) * (w 3) + w 4))) + (((-2) * (w 5) + ((-2) * (w 6) + (-6) * (w 7))) + ((-(w 8)) + (8 * (w 9) + 2 * (w 12)))))) ^ 2) + (4739 / 5000000 : ℝ) * (((((3 * (w 0) + ((-(w 1)) + (-3) * (w 2))) + ((-3) * (w 3) + (4 * (w 4) + 2 * (w 5)))) + (((-3) * (w 6) + (3 * (w 7) + 6 * (w 8))) + ((-(w 9)) + (5 * (w 10) + (-5) * (w 11)))))) ^ 2)) + ((5501 / 10000000 : ℝ) * (((((8 * (w 1) + (-6) * (w 2)) + ((-7) * (w 3) + ((-(w 4)) + (-(w 5))))) + (((-2) * (w 6) + (w 8 + 8 * (w 9))) + ((-3) * (w 10) + (3 * (w 11) + (-5) * (w 12)))))) ^ 2) + ((413 / 2000000 : ℝ) * (((((4 * (w 1) + (-3) * (w 2)) + ((-3) * (w 3) + ((-(w 4)) + (-(w 5))))) + (((-(w 6)) + (w 8 + 4 * (w 9))) + ((-(w 10)) + (w 11 + (-3) * (w 12)))))) ^ 2) + (2509 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + (-(w 2)))) + ((-2) * (w 3) + (2 * (w 4) + (-(w 5))))) + ((3 * (w 6) + (6 * (w 7) + 3 * (w 8))) + (((-(w 9)) + w 10) + ((-(w 11)) + (-4) * (w 12)))))) ^ 2)))) + (((4293 / 10000000 : ℝ) * (((((5 * (w 0) + ((-3) * (w 1) + (-4) * (w 2))) + ((-6) * (w 3) + ((-2) * (w 4) + (-4) * (w 5)))) + ((8 * (w 6) + ((-4) * (w 7) + 2 * (w 8))) + ((-5) * (w 10) + ((-2) * (w 11) + 7 * (w 12)))))) ^ 2) + ((14653 / 640000000 : ℝ) * (w 0 * w 0) + (11833 / 320000000 : ℝ) * (w 0 * w 1))) + ((14221 / 320000000 : ℝ) * (w 0 * w 2) + ((14073 / 320000000 : ℝ) * (w 0 * w 3) + (2989 / 64000000 : ℝ) * (w 0 * w 4)))))))) + (((((((14097 / 320000000 : ℝ) * (w 0 * w 5) + (14241 / 320000000 : ℝ) * (w 0 * w 6)) + ((14341 / 320000000 : ℝ) * (w 0 * w 7) + ((14389 / 320000000 : ℝ) * (w 0 * w 8) + (12877 / 320000000 : ℝ) * (w 0 * w 9)))) + (((2901 / 64000000 : ℝ) * (w 0 * w 10) + (2573 / 64000000 : ℝ) * (w 0 * w 11)) + ((14981 / 320000000 : ℝ) * (w 0 * w 12) + ((15413 / 640000000 : ℝ) * (w 1 * w 1) + (593 / 12800000 : ℝ) * (w 1 * w 2))))) + ((((3121 / 64000000 : ℝ) * (w 1 * w 3) + (2361 / 64000000 : ℝ) * (w 1 * w 4)) + ((13901 / 320000000 : ℝ) * (w 1 * w 5) + ((14781 / 320000000 : ℝ) * (w 1 * w 6) + (12449 / 320000000 : ℝ) * (w 1 * w 7)))) + (((11697 / 320000000 : ℝ) * (w 1 * w 8) + ((14057 / 320000000 : ℝ) * (w 1 * w 9) + (2529 / 64000000 : ℝ) * (w 1 * w 10))) + ((15517 / 320000000 : ℝ) * (w 1 * w 11) + ((13857 / 320000000 : ℝ) * (w 1 * w 12) + (13213 / 640000000 : ℝ) * (w 2 * w 2)))))) + (((((13001 / 320000000 : ℝ) * (w 2 * w 3) + (2813 / 64000000 : ℝ) * (w 2 * w 4)) + ((13697 / 320000000 : ℝ) * (w 2 * w 5) + ((13137 / 320000000 : ℝ) * (w 2 * w 6) + (14613 / 320000000 : ℝ) * (w 2 * w 7)))) + (((14469 / 320000000 : ℝ) * (w 2 * w 8) + ((14653 / 320000000 : ℝ) * (w 2 * w 9) + (577 / 12800000 : ℝ) * (w 2 * w 10))) + ((14193 / 320000000 : ℝ) * (w 2 * w 11) + ((12597 / 320000000 : ℝ) * (w 2 * w 12) + (12661 / 640000000 : ℝ) * (w 3 * w 3))))) + ((((13661 / 320000000 : ℝ) * (w 3 * w 4) + (13517 / 320000000 : ℝ) * (w 3 * w 5)) + ((13277 / 320000000 : ℝ) * (w 3 * w 6) + ((13921 / 320000000 : ℝ) * (w 3 * w 7) + (14001 / 320000000 : ℝ) * (w 3 * w 8)))) + (((3093 / 64000000 : ℝ) * (w 3 * w 9) + ((13669 / 320000000 : ℝ) * (w 3 * w 10) + (14653 / 320000000 : ℝ) * (w 3 * w 11))) + ((12577 / 320000000 : ℝ) * (w 3 * w 12) + ((15109 / 640000000 : ℝ) * (w 4 * w 4) + (14037 / 320000000 : ℝ) * (w 4 * w 5))))))) + ((((((14437 / 320000000 : ℝ) * (w 4 * w 6) + (14281 / 320000000 : ℝ) * (w 4 * w 7)) + ((14809 / 320000000 : ℝ) * (w 4 * w 8) + ((12721 / 320000000 : ℝ) * (w 4 * w 9) + (13901 / 320000000 : ℝ) * (w 4 * w 10)))) + (((12613 / 320000000 : ℝ) * (w 4 * w 11) + (15177 / 320000000 : ℝ) * (w 4 * w 12)) + ((14181 / 640000000 : ℝ) * (w 5 * w 5) + ((14069 / 320000000 : ℝ) * (w 5 * w 6) + (13529 / 320000000 : ℝ) * (w 5 * w 7))))) + ((((13833 / 320000000 : ℝ) * (w 5 * w 8) + (13889 / 320000000 : ℝ) * (w 5 * w 9)) + ((13213 / 320000000 : ℝ) * (w 5 * w 10) + ((13941 / 320000000 : ℝ) * (w 5 * w 11) + (14201 / 320000000 : ℝ) * (w 5 * w 12)))) + (((12357 / 640000000 : ℝ) * (w 6 * w 6) + ((3029 / 64000000 : ℝ) * (w 6 * w 7) + (15289 / 320000000 : ℝ) * (w 6 * w 8))) + ((14257 / 320000000 : ℝ) * (w 6 * w 9) + ((15213 / 320000000 : ℝ) * (w 6 * w 10) + (13477 / 320000000 : ℝ) * (w 6 * w 11)))))) + (((((12649 / 320000000 : ℝ) * (w 6 * w 12) + (13133 / 640000000 : ℝ) * (w 7 * w 7)) + ((13341 / 320000000 : ℝ) * (w 7 * w 8) + ((13333 / 320000000 : ℝ) * (w 7 * w 9) + (13521 / 320000000 : ℝ) * (w 7 * w 10)))) + (((13577 / 320000000 : ℝ) * (w 7 * w 11) + ((15309 / 320000000 : ℝ) * (w 7 * w 12) + (13549 / 640000000 : ℝ) * (w 8 * w 8))) + ((12997 / 320000000 : ℝ) * (w 8 * w 9) + ((13569 / 320000000 : ℝ) * (w 8 * w 10) + (2597 / 64000000 : ℝ) * (w 8 * w 11))))) + ((((3161 / 64000000 : ℝ) * (w 8 * w 12) + (13661 / 640000000 : ℝ) * (w 9 * w 9)) + ((13497 / 320000000 : ℝ) * (w 9 * w 10) + ((14353 / 320000000 : ℝ) * (w 9 * w 11) + (2833 / 64000000 : ℝ) * (w 9 * w 12)))) + (((541 / 25600000 : ℝ) * (w 10 * w 10) + ((2761 / 64000000 : ℝ) * (w 10 * w 11) + (14833 / 320000000 : ℝ) * (w 10 * w 12))) + ((15173 / 640000000 : ℝ) * (w 11 * w 11) + ((2581 / 64000000 : ℝ) * (w 11 * w 12) + (13261 / 640000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (mul_nonneg (by norm_num) (mul_nonneg h4 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h32)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h42)) (mul_nonneg (by norm_num) (mul_nonneg h14 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h36)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h25)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (mul_nonneg (by norm_num) (mul_nonneg h17 h26))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h36)) (mul_nonneg (by norm_num) (mul_nonneg h17 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h21)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h27)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (mul_nonneg (by norm_num) (mul_nonneg h25 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h34)) (mul_nonneg (by norm_num) (mul_nonneg h26 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h41)) (mul_nonneg (by norm_num) (mul_nonneg h27 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h34)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h34 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h40)) square0))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg square1 square2) (add_nonneg square3 (add_nonneg square4 square5))) (add_nonneg (add_nonneg square6 (add_nonneg square7 square8)) (add_nonneg square9 (add_nonneg square10 square11)))) (add_nonneg (add_nonneg (add_nonneg square12 square13) (add_nonneg square14 (add_nonneg square15 square16))) (add_nonneg (add_nonneg square17 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, cut82, take081_0, take081_1, take081_2, take081_3, take081_4, take081_5, take081_6, take081_7, take081_8, take081_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take081_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take081_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take081_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take081_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take081_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take081_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take081_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take081_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take081_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take081_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell081
end E128Session82f0.QFull
