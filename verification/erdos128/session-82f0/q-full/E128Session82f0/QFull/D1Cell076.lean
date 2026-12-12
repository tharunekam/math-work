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

def take076_0 (w : W) : W := fun i => match i.val with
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
  | 10 => 0
  | 11 => mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9)))
  | _ => 0

def take076_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take076_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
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
  | _ => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))

def take076_3 (w : W) : W := fun i => match i.val with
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

def take076_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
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
  | _ => mass w / 2 - ((w 1 + w 5) + (w 6 + (w 8 + w 11)))

def take076_5 (w : W) : W := fun i => match i.val with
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

def take076_6 (w : W) : W := fun i => match i.val with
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

def take076_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take076_8 (w : W) : W := fun i => match i.val with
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

def take076_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take076_10 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 1 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | _ => w 12

theorem cell076 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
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
    (h38 : 0 ≤ cut78 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9))) := by
    calc
      0 ≤ ((f2 w + (f7 w + f13 w)) + ((f19 w + cut76 w) + (cut78 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9)))) := by
    calc
      0 ≤ ((f9 w + (f10 w + f15 w)) + (f19 w + ((-(cut45 w)) + cut78 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap0 : ∀ i, 0 ≤ take076_0 w i ∧ take076_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take076_0 w) = mass w / 2 := by
    norm_num [mass, take076_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f7 w + (f9 w + f13 w)) + (f15 w + (cut76 w + cut78 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap1 : ∀ i, 0 ≤ take076_1 w i ∧ take076_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take076_1 w) = mass w / 2 := by
    norm_num [mass, take076_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f7 w + (f9 w + f13 w)) + (f15 w + (cut76 w + cut78 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f9 w + f10 w)) + (f19 w + ((-(cut45 w)) + cut78 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap2 : ∀ i, 0 ≤ take076_2 w i ∧ take076_2 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take076_2 w) = mass w / 2 := by
    norm_num [mass, take076_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f8 w + (f9 w + f10 w)) + ((f19 w + (-(cut45 w))) + (cut78 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f7 w + f13 w)) + (f19 w + (cut76 w + cut78 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap3 : ∀ i, 0 ≤ take076_3 w i ∧ take076_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take076_3 w) = mass w / 2 := by
    norm_num [mass, take076_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 1 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f7 w + (f9 w + f13 w)) + ((f19 w + cut76 w) + (cut78 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi4 : 0 ≤ w 12 - (mass w / 2 - ((w 1 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (cut78 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap4 : ∀ i, 0 ≤ take076_4 w i ∧ take076_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
  have mass4 : mass (take076_4 w) = mass w / 2 := by
    norm_num [mass, take076_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap5 : ∀ i, 0 ≤ take076_5 w i ∧ take076_5 w i ≤ w i := by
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
  have mass5 : mass (take076_5 w) = mass w / 2 := by
    norm_num [mass, take076_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi6 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut76 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap6 : ∀ i, 0 ≤ take076_6 w i ∧ take076_6 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take076_6 w) = mass w / 2 := by
    norm_num [mass, take076_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f8 w + (f10 w + f13 w)) + (f19 w + ((-(cut45 w)) + cut78 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi7 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut76 w + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap7 : ∀ i, 0 ≤ take076_7 w i ∧ take076_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take076_7 w) = mass w / 2 := by
    norm_num [mass, take076_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi8 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap8 : ∀ i, 0 ≤ take076_8 w i ∧ take076_8 w i ≤ w i := by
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
  have mass8 : mass (take076_8 w) = mass w / 2 := by
    norm_num [mass, take076_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi9 : 0 ≤ w 8 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f8 w + (f10 w + f13 w)) + ((f19 w + cut76 w) + (cut78 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap9 : ∀ i, 0 ≤ take076_9 w i ∧ take076_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take076_9 w) = mass w / 2 := by
    norm_num [mass, take076_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 1 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f7 w + (f13 w + 2 * (f19 w))) + (cut76 w + (cut78 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have hi10 : 0 ≤ w 11 - (mass w / 2 - ((w 1 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut78 w + (w 1 + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78] ; ring
  have cap10 : ∀ i, 0 ≤ take076_10 w i ∧ take076_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take076_10 w) = mass w / 2 := by
    norm_num [mass, take076_10] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((1 / 8 : ℝ) * (energy (take076_0 w)) + (29 / 200 : ℝ) * (energy (take076_1 w))) + ((3 / 200 : ℝ) * (energy (take076_2 w)) + ((6 / 25 : ℝ) * (energy (take076_3 w)) + (39 / 1000 : ℝ) * (energy (take076_4 w))))) + (((63 / 1000 : ℝ) * (energy (take076_5 w)) + ((7 / 250 : ℝ) * (energy (take076_6 w)) + (63 / 500 : ℝ) * (energy (take076_7 w)))) + ((13 / 250 : ℝ) * (energy (take076_8 w)) + ((13 / 500 : ℝ) * (energy (take076_9 w)) + (141 / 1000 : ℝ) * (energy (take076_10 w)))))) := by
    calc
      0 ≤ ((((((((77 / 500 : ℝ) * ((w 0) * (f17 w)) + (103 / 1000 : ℝ) * ((w 1) * (f13 w))) + ((293 / 500 : ℝ) * ((w 1) * (cut76 w)) + ((57 / 500 : ℝ) * ((w 2) * (f19 w)) + (39 / 500 : ℝ) * ((w 3) * (cut78 w))))) + (((21 / 200 : ℝ) * ((w 4) * (f13 w)) + (41 / 1000 : ℝ) * ((w 4) * (f16 w))) + ((41 / 1000 : ℝ) * ((w 4) * (f20 w)) + ((39 / 1000 : ℝ) * ((w 4) * ((-(cut45 w)))) + (69 / 500 : ℝ) * ((w 5) * (f19 w)))))) + ((((33 / 200 : ℝ) * ((w 6) * (cut76 w)) + (1 / 40 : ℝ) * ((w 6) * (cut78 w))) + ((17 / 125 : ℝ) * ((w 8) * (cut78 w)) + ((33 / 250 : ℝ) * ((w 9) * (f2 w)) + (21 / 200 : ℝ) * ((w 9) * ((-(cut45 w))))))) + (((391 / 1000 : ℝ) * ((w 10) * (f2 w)) + ((27 / 500 : ℝ) * ((w 10) * (f7 w)) + (6 / 25 : ℝ) * ((w 10) * (f20 w)))) + ((189 / 1000 : ℝ) * ((w 10) * (cut76 w)) + ((1 / 1000 : ℝ) * ((f0 w) * (f20 w)) + (11 / 200 : ℝ) * ((f2 w) * (f6 w))))))) + (((((27 / 125 : ℝ) * ((f2 w) * (f7 w)) + (7 / 100 : ℝ) * ((f2 w) * (f10 w))) + ((79 / 500 : ℝ) * ((f2 w) * (f13 w)) + ((43 / 500 : ℝ) * ((f2 w) * (f15 w)) + (7 / 1000 : ℝ) * ((f2 w) * (f16 w))))) + (((3 / 40 : ℝ) * ((f2 w) * (f17 w)) + (53 / 500 : ℝ) * ((f2 w) * (f18 w))) + ((23 / 40 : ℝ) * ((f2 w) * (cut78 w)) + ((33 / 200 : ℝ) * ((f6 w) * (f8 w)) + (11 / 200 : ℝ) * ((f6 w) * (f16 w)))))) + ((((11 / 200 : ℝ) * ((f6 w) * (f20 w)) + (49 / 500 : ℝ) * ((f7 w) * (f7 w))) + ((23 / 500 : ℝ) * ((f7 w) * (f9 w)) + ((11 / 125 : ℝ) * ((f7 w) * (f10 w)) + (19 / 100 : ℝ) * ((f8 w) * (f8 w))))) + (((3 / 1000 : ℝ) * ((f8 w) * (f12 w)) + ((11 / 125 : ℝ) * ((f8 w) * (f13 w)) + (147 / 1000 : ℝ) * ((f8 w) * (cut78 w)))) + ((89 / 500 : ℝ) * ((f9 w) * (f13 w)) + ((207 / 1000 : ℝ) * ((f9 w) * (f20 w)) + (93 / 1000 : ℝ) * ((f9 w) * ((-(cut45 w)))))))))) + ((((((33 / 250 : ℝ) * ((f9 w) * (cut76 w)) + (49 / 1000 : ℝ) * ((f9 w) * (cut78 w))) + ((23 / 1000 : ℝ) * ((f10 w) * (f10 w)) + ((37 / 100 : ℝ) * ((f10 w) * (f13 w)) + (19 / 100 : ℝ) * ((f10 w) * (f14 w))))) + (((39 / 1000 : ℝ) * ((f10 w) * (f17 w)) + (49 / 500 : ℝ) * ((f10 w) * (f20 w))) + ((277 / 1000 : ℝ) * ((f10 w) * (cut76 w)) + ((57 / 500 : ℝ) * ((f12 w) * (f15 w)) + (39 / 1000 : ℝ) * ((f12 w) * (f16 w)))))) + ((((19 / 500 : ℝ) * ((f12 w) * (f20 w)) + (21 / 200 : ℝ) * ((f13 w) * (f16 w))) + ((9 / 250 : ℝ) * ((f13 w) * (f17 w)) + ((4 / 25 : ℝ) * ((f13 w) * ((-(cut0 w)))) + (79 / 500 : ℝ) * ((f13 w) * ((-(cut45 w))))))) + (((13 / 125 : ℝ) * ((f14 w) * (f14 w)) + ((9 / 250 : ℝ) * ((f14 w) * (f17 w)) + (7 / 1000 : ℝ) * ((f14 w) * (f19 w)))) + ((127 / 1000 : ℝ) * ((f14 w) * (cut76 w)) + ((21 / 200 : ℝ) * ((f15 w) * (f16 w)) + (33 / 1000 : ℝ) * ((f15 w) * (f19 w))))))) + (((((2 / 25 : ℝ) * ((f16 w) * (f19 w)) + (157 / 1000 : ℝ) * ((f16 w) * (cut78 w))) + ((39 / 1000 : ℝ) * ((f17 w) * ((-(cut45 w)))) + ((9 / 250 : ℝ) * ((f17 w) * (cut76 w)) + (17 / 50 : ℝ) * ((f19 w) * (f20 w))))) + (((1 / 100 : ℝ) * ((f19 w) * ((-(cut45 w)))) + ((31 / 1000 : ℝ) * ((f19 w) * (cut76 w)) + (11 / 100 : ℝ) * ((f19 w) * (cut78 w)))) + ((3 / 50 : ℝ) * ((f20 w) * ((-(cut45 w)))) + ((411 / 1000 : ℝ) * ((f20 w) * (cut78 w)) + (1 / 100 : ℝ) * (((-(cut0 w))) * ((-(cut45 w)))))))) + ((((73 / 1000 : ℝ) * (((-(cut0 w))) * (cut78 w)) + (51 / 1000 : ℝ) * (((-(cut45 w))) * ((-(cut45 w))))) + ((11 / 500 : ℝ) * (((-(cut45 w))) * (cut78 w)) + ((73 / 500 : ℝ) * ((cut76 w) * (cut76 w)) + (39 / 1000 : ℝ) * ((cut77 w) * (cut78 w))))) + (((99 / 64000 : ℝ) * (w 0 * w 0) + ((51 / 32000 : ℝ) * (w 0 * w 1) + (151 / 32000 : ℝ) * (w 0 * w 2))) + ((119 / 32000 : ℝ) * (w 0 * w 3) + ((27 / 6400 : ℝ) * (w 0 * w 4) + (131 / 32000 : ℝ) * (w 0 * w 5)))))))) + (((((((107 / 32000 : ℝ) * (w 0 * w 6) + (131 / 32000 : ℝ) * (w 0 * w 7)) + ((111 / 32000 : ℝ) * (w 0 * w 8) + ((99 / 32000 : ℝ) * (w 0 * w 9) + (139 / 32000 : ℝ) * (w 0 * w 10)))) + (((43 / 32000 : ℝ) * (w 0 * w 11) + (23 / 6400 : ℝ) * (w 0 * w 12)) + ((67 / 64000 : ℝ) * (w 1 * w 1) + ((199 / 32000 : ℝ) * (w 1 * w 2) + (199 / 32000 : ℝ) * (w 1 * w 3))))) + ((((151 / 32000 : ℝ) * (w 1 * w 4) + (23 / 6400 : ℝ) * (w 1 * w 5)) + ((91 / 32000 : ℝ) * (w 1 * w 6) + ((147 / 32000 : ℝ) * (w 1 * w 7) + (63 / 32000 : ℝ) * (w 1 * w 8)))) + (((83 / 32000 : ℝ) * (w 1 * w 9) + ((31 / 6400 : ℝ) * (w 1 * w 10) + (59 / 32000 : ℝ) * (w 1 * w 11))) + ((131 / 32000 : ℝ) * (w 1 * w 12) + ((139 / 64000 : ℝ) * (w 2 * w 2) + (139 / 32000 : ℝ) * (w 2 * w 3)))))) + (((((91 / 32000 : ℝ) * (w 2 * w 4) + (87 / 32000 : ℝ) * (w 2 * w 5)) + ((63 / 32000 : ℝ) * (w 2 * w 6) + ((87 / 32000 : ℝ) * (w 2 * w 7) + (99 / 32000 : ℝ) * (w 2 * w 8)))) + (((119 / 32000 : ℝ) * (w 2 * w 9) + (63 / 32000 : ℝ) * (w 2 * w 10)) + ((19 / 6400 : ℝ) * (w 2 * w 11) + ((103 / 32000 : ℝ) * (w 2 * w 12) + (139 / 64000 : ℝ) * (w 3 * w 3))))) + ((((91 / 32000 : ℝ) * (w 3 * w 4) + (87 / 32000 : ℝ) * (w 3 * w 5)) + ((63 / 32000 : ℝ) * (w 3 * w 6) + ((87 / 32000 : ℝ) * (w 3 * w 7) + (99 / 32000 : ℝ) * (w 3 * w 8)))) + (((119 / 32000 : ℝ) * (w 3 * w 9) + ((63 / 32000 : ℝ) * (w 3 * w 10) + (19 / 6400 : ℝ) * (w 3 * w 11))) + ((103 / 32000 : ℝ) * (w 3 * w 12) + ((107 / 64000 : ℝ) * (w 4 * w 4) + (103 / 32000 : ℝ) * (w 4 * w 5))))))) + ((((((79 / 32000 : ℝ) * (w 4 * w 6) + (103 / 32000 : ℝ) * (w 4 * w 7)) + ((23 / 6400 : ℝ) * (w 4 * w 8) + ((27 / 6400 : ℝ) * (w 4 * w 9) + (79 / 32000 : ℝ) * (w 4 * w 10)))) + (((111 / 32000 : ℝ) * (w 4 * w 11) + (87 / 32000 : ℝ) * (w 4 * w 12)) + ((99 / 64000 : ℝ) * (w 5 * w 5) + ((107 / 32000 : ℝ) * (w 5 * w 6) + (99 / 32000 : ℝ) * (w 5 * w 7))))) + ((((111 / 32000 : ℝ) * (w 5 * w 8) + (131 / 32000 : ℝ) * (w 5 * w 9)) + ((107 / 32000 : ℝ) * (w 5 * w 10) + ((107 / 32000 : ℝ) * (w 5 * w 11) + (23 / 6400 : ℝ) * (w 5 * w 12)))) + (((23 / 12800 : ℝ) * (w 6 * w 6) + ((3 / 1280 : ℝ) * (w 6 * w 7) + (119 / 32000 : ℝ) * (w 6 * w 8))) + ((107 / 32000 : ℝ) * (w 6 * w 9) + ((23 / 6400 : ℝ) * (w 6 * w 10) + (23 / 6400 : ℝ) * (w 6 * w 11)))))) + (((((31 / 6400 : ℝ) * (w 6 * w 12) + (99 / 64000 : ℝ) * (w 7 * w 7)) + ((111 / 32000 : ℝ) * (w 7 * w 8) + ((131 / 32000 : ℝ) * (w 7 * w 9) + (107 / 32000 : ℝ) * (w 7 * w 10)))) + (((107 / 32000 : ℝ) * (w 7 * w 11) + ((23 / 6400 : ℝ) * (w 7 * w 12) + (123 / 64000 : ℝ) * (w 8 * w 8))) + ((111 / 32000 : ℝ) * (w 8 * w 9) + ((119 / 32000 : ℝ) * (w 8 * w 10) + (87 / 32000 : ℝ) * (w 8 * w 11))))) + ((((127 / 32000 : ℝ) * (w 8 * w 12) + (99 / 64000 : ℝ) * (w 9 * w 9)) + ((139 / 32000 : ℝ) * (w 9 * w 10) + ((3 / 1280 : ℝ) * (w 9 * w 11) + (23 / 6400 : ℝ) * (w 9 * w 12)))) + (((51 / 64000 : ℝ) * (w 10 * w 10) + ((147 / 32000 : ℝ) * (w 10 * w 11) + (59 / 32000 : ℝ) * (w 10 * w 12))) + ((23 / 12800 : ℝ) * (w 11 * w 11) + ((31 / 6400 : ℝ) * (w 11 * w 12) + (67 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h30)) (mul_nonneg (by norm_num) (mul_nonneg h1 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h32)) (mul_nonneg (by norm_num) (mul_nonneg h3 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h26)) (mul_nonneg (by norm_num) (mul_nonneg h4 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h35)) (mul_nonneg (by norm_num) (mul_nonneg h5 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h36)) (mul_nonneg (by norm_num) (mul_nonneg h6 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h15)) (mul_nonneg (by norm_num) (mul_nonneg h9 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h20)) (mul_nonneg (by norm_num) (mul_nonneg h10 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h21 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (mul_nonneg (by norm_num) (mul_nonneg h21 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h36)) (mul_nonneg (by norm_num) (mul_nonneg h22 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h30)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h25 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h33)) (mul_nonneg (by norm_num) (mul_nonneg h26 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h34)) (mul_nonneg (by norm_num) (mul_nonneg h26 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h30)) (mul_nonneg (by norm_num) (mul_nonneg h27 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h29)) (mul_nonneg (by norm_num) (mul_nonneg h28 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (mul_nonneg (by norm_num) (mul_nonneg h29 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h36)) (mul_nonneg (by norm_num) (mul_nonneg h32 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h36)) (mul_nonneg (by norm_num) (mul_nonneg h32 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h38)) (mul_nonneg (by norm_num) (mul_nonneg h35 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h36)) (mul_nonneg (by norm_num) (mul_nonneg h37 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, take076_0, take076_1, take076_2, take076_3, take076_4, take076_5, take076_6, take076_7, take076_8, take076_9, take076_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take076_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take076_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take076_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take076_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take076_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take076_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take076_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take076_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take076_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take076_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take076_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell076
end E128Session82f0.QFull
