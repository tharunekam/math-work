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

def take119_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11)))
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take119_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take119_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))

def take119_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + w 6) + (w 8 + w 12))
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take119_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12)))
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take119_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take119_6 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take119_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take119_8 (w : W) : W := fun i => match i.val with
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

def take119_9 (w : W) : W := fun i => match i.val with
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

theorem cell119 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (_h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ (-(cut84 w)))
    (h38 : 0 ≤ cut119 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((f5 w + (f10 w + f13 w)) + (f15 w + ((-(cut84 w)) + cut119 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have cap0 : ∀ i, 0 ≤ take119_0 w i ∧ take119_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take119_0 w) = mass w / 2 := by
    norm_num [mass, take119_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f5 w + (f10 w + f13 w)) + (f15 w + ((-(cut76 w)) + cut119 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have cap1 : ∀ i, 0 ≤ take119_1 w i ∧ take119_1 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take119_1 w) = mass w / 2 := by
    norm_num [mass, take119_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f1 w + (f5 w + f10 w)) + (f15 w + ((-(cut76 w)) + cut119 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have cap2 : ∀ i, 0 ≤ take119_2 w i ∧ take119_2 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take119_2 w) = mass w / 2 := by
    norm_num [mass, take119_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + w 12)) := by
    calc
      0 ≤ (f15 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have hi3 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + w 12))) := by
    calc
      0 ≤ cut119 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have cap3 : ∀ i, 0 ≤ take119_3 w i ∧ take119_3 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take119_3 w) = mass w / 2 := by
    norm_num [mass, take119_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f5 w + (f10 w + f15 w)) + ((f19 w + (-(cut76 w))) + (cut119 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have hi4 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (cut119 w + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have cap4 : ∀ i, 0 ≤ take119_4 w i ∧ take119_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take119_4 w) = mass w / 2 := by
    norm_num [mass, take119_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have hi5 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have cap5 : ∀ i, 0 ≤ take119_5 w i ∧ take119_5 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take119_5 w) = mass w / 2 := by
    norm_num [mass, take119_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have hi6 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have cap6 : ∀ i, 0 ≤ take119_6 w i ∧ take119_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take119_6 w) = mass w / 2 := by
    norm_num [mass, take119_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f5 w + (f10 w + f15 w)) + (f19 w + ((-(cut76 w)) + cut119 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have hi7 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f13 w)) + (f15 w + ((-(cut84 w)) + cut119 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have cap7 : ∀ i, 0 ≤ take119_7 w i ∧ take119_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take119_7 w) = mass w / 2 := by
    norm_num [mass, take119_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f10 w + (f13 w + f14 w)) + (f15 w + ((-(cut84 w)) + cut119 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have hi8 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f0 w) + ((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f5 w))) + (((1 / 2 : ℝ) * (f19 w) + (1 / 2 : ℝ) * ((-(cut76 w)))) + (cut119 w + (1 / 2 : ℝ) * (w 2)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have cap8 : ∀ i, 0 ≤ take119_8 w i ∧ take119_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take119_8 w) = mass w / 2 := by
    norm_num [mass, take119_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f10 w + f13 w) + (2 * (f15 w) + ((-(cut84 w)) + cut119 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have hi9 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f5 w + f10 w)) + (f19 w + ((-(cut76 w)) + cut119 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119] ; ring
  have cap9 : ∀ i, 0 ≤ take119_9 w i ∧ take119_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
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
  have mass9 : mass (take119_9 w) = mass w / 2 := by
    norm_num [mass, take119_9] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((563 / 10000 : ℝ) * (energy (take119_0 w)) + (107 / 10000 : ℝ) * (energy (take119_1 w))) + ((1 / 400 : ℝ) * (energy (take119_2 w)) + ((531 / 5000 : ℝ) * (energy (take119_3 w)) + (487 / 10000 : ℝ) * (energy (take119_4 w))))) + (((1009 / 10000 : ℝ) * (energy (take119_5 w)) + (4229 / 10000 : ℝ) * (energy (take119_6 w))) + ((917 / 10000 : ℝ) * (energy (take119_7 w)) + ((23 / 250 : ℝ) * (energy (take119_8 w)) + (681 / 10000 : ℝ) * (energy (take119_9 w)))))) := by
    calc
      0 ≤ ((((((((93 / 5000 : ℝ) * ((w 0) * (f8 w)) + (6087 / 10000 : ℝ) * ((w 0) * (cut119 w))) + ((621 / 5000 : ℝ) * ((w 2) * (f2 w)) + (8457 / 10000 : ℝ) * ((w 2) * (f13 w)))) + (((7411 / 10000 : ℝ) * ((w 2) * (f19 w)) + (26 / 625 : ℝ) * ((w 5) * (f1 w))) + ((783 / 10000 : ℝ) * ((w 5) * (f8 w)) + ((3603 / 10000 : ℝ) * ((w 5) * (f10 w)) + (2193 / 10000 : ℝ) * ((w 5) * (f15 w)))))) + ((((26 / 625 : ℝ) * ((w 5) * ((-(cut84 w)))) + (71 / 10000 : ℝ) * ((w 7) * (f10 w))) + ((2077 / 10000 : ℝ) * ((w 10) * (f5 w)) + ((39 / 400 : ℝ) * ((w 10) * (f13 w)) + (3763 / 10000 : ℝ) * ((f1 w) * (f2 w))))) + (((1549 / 5000 : ℝ) * ((f1 w) * (f10 w)) + (47 / 1000 : ℝ) * ((f1 w) * (f15 w))) + ((51 / 10000 : ℝ) * ((f1 w) * (f18 w)) + ((5167 / 10000 : ℝ) * ((f1 w) * (f19 w)) + (1619 / 10000 : ℝ) * ((f2 w) * (f2 w))))))) + (((((6169 / 10000 : ℝ) * ((f2 w) * (f4 w)) + (8263 / 10000 : ℝ) * ((f2 w) * (f8 w))) + ((351 / 1250 : ℝ) * ((f2 w) * (f10 w)) + ((523 / 5000 : ℝ) * ((f2 w) * (f17 w)) + (231 / 2500 : ℝ) * ((f2 w) * ((-(cut84 w))))))) + (((8457 / 10000 : ℝ) * ((f4 w) * (f10 w)) + (261 / 10000 : ℝ) * ((f5 w) * (f6 w))) + ((327 / 5000 : ℝ) * ((f5 w) * (f10 w)) + ((761 / 10000 : ℝ) * ((f5 w) * (f14 w)) + (81 / 1250 : ℝ) * ((f5 w) * (f15 w)))))) + ((((5087 / 10000 : ℝ) * ((f5 w) * (f18 w)) + (5377 / 10000 : ℝ) * ((f5 w) * (f19 w))) + ((373 / 1000 : ℝ) * ((f5 w) * (f20 w)) + ((751 / 5000 : ℝ) * ((f5 w) * ((-(cut84 w)))) + (3293 / 10000 : ℝ) * ((f5 w) * (cut119 w))))) + (((1087 / 5000 : ℝ) * ((f6 w) * (f8 w)) + (17 / 125 : ℝ) * ((f6 w) * (f15 w))) + ((747 / 2500 : ℝ) * ((f8 w) * (f10 w)) + ((21 / 80 : ℝ) * ((f8 w) * (f13 w)) + (2123 / 10000 : ℝ) * ((f8 w) * (f18 w)))))))) + ((((((2173 / 2500 : ℝ) * ((f8 w) * (f19 w)) + (1827 / 10000 : ℝ) * ((f8 w) * (cut119 w))) + ((2213 / 10000 : ℝ) * ((f9 w) * (f10 w)) + ((7123 / 10000 : ℝ) * ((f10 w) * (f10 w)) + (6229 / 10000 : ℝ) * ((f10 w) * (f15 w))))) + (((513 / 5000 : ℝ) * ((f10 w) * (f18 w)) + (2287 / 5000 : ℝ) * ((f10 w) * ((-(cut84 w))))) + ((889 / 2500 : ℝ) * ((f10 w) * (cut119 w)) + ((203 / 10000 : ℝ) * ((f11 w) * (cut119 w)) + (41 / 625 : ℝ) * ((f12 w) * (cut119 w)))))) + ((((1641 / 5000 : ℝ) * ((f13 w) * (f13 w)) + (209 / 5000 : ℝ) * ((f13 w) * ((-(cut76 w))))) + ((689 / 2500 : ℝ) * ((f13 w) * (cut119 w)) + ((807 / 2500 : ℝ) * ((f14 w) * ((-(cut84 w)))) + (731 / 5000 : ℝ) * ((f15 w) * (f18 w))))) + (((389 / 10000 : ℝ) * ((f15 w) * ((-(cut84 w)))) + (523 / 5000 : ℝ) * ((f17 w) * (f19 w))) + ((41 / 625 : ℝ) * ((f17 w) * (cut119 w)) + ((147 / 5000 : ℝ) * ((f18 w) * ((-(cut0 w)))) + (1731 / 5000 : ℝ) * ((f18 w) * ((-(cut76 w))))))))) + (((((139 / 2000 : ℝ) * ((f18 w) * (cut119 w)) + (43 / 2000 : ℝ) * ((f19 w) * (f19 w))) + ((197 / 1000 : ℝ) * ((f19 w) * ((-(cut76 w)))) + ((651 / 1250 : ℝ) * ((f19 w) * (cut119 w)) + (473 / 2000 : ℝ) * ((f20 w) * ((-(cut76 w))))))) + (((1391 / 10000 : ℝ) * ((f20 w) * (cut119 w)) + (1681 / 10000 : ℝ) * (((-(cut84 w))) * ((-(cut84 w))))) + ((141 / 2000 : ℝ) * ((cut119 w) * (cut119 w)) + ((171 / 640000 : ℝ) * (w 0 * w 0) + (211 / 320000 : ℝ) * (w 0 * w 1))))) + ((((12963 / 64000 : ℝ) * (w 0 * w 2) + (223 / 320000 : ℝ) * (w 0 * w 3)) + ((43 / 64000 : ℝ) * (w 0 * w 4) + ((223 / 320000 : ℝ) * (w 0 * w 5) + (227 / 320000 : ℝ) * (w 0 * w 6)))) + (((243 / 320000 : ℝ) * (w 0 * w 7) + (199 / 320000 : ℝ) * (w 0 * w 8)) + ((239 / 320000 : ℝ) * (w 0 * w 9) + ((47 / 64000 : ℝ) * (w 0 * w 10) + (191 / 320000 : ℝ) * (w 0 * w 11)))))))) + (((((((243 / 320000 : ℝ) * (w 0 * w 12) + (187 / 640000 : ℝ) * (w 1 * w 1)) + ((43 / 64000 : ℝ) * (w 1 * w 2) + (231 / 320000 : ℝ) * (w 1 * w 3))) + (((223 / 320000 : ℝ) * (w 1 * w 4) + (199 / 320000 : ℝ) * (w 1 * w 5)) + ((47 / 64000 : ℝ) * (w 1 * w 6) + ((251 / 320000 : ℝ) * (w 1 * w 7) + (207 / 320000 : ℝ) * (w 1 * w 8))))) + ((((247 / 320000 : ℝ) * (w 1 * w 9) + (243 / 320000 : ℝ) * (w 1 * w 10)) + ((199 / 320000 : ℝ) * (w 1 * w 11) + ((219 / 320000 : ℝ) * (w 1 * w 12) + (179 / 640000 : ℝ) * (w 2 * w 2)))) + (((39 / 64000 : ℝ) * (w 2 * w 3) + (219 / 320000 : ℝ) * (w 2 * w 4)) + ((227 / 320000 : ℝ) * (w 2 * w 5) + ((199 / 320000 : ℝ) * (w 2 * w 6) + (247 / 320000 : ℝ) * (w 2 * w 7)))))) + (((((203 / 320000 : ℝ) * (w 2 * w 8) + (243 / 320000 : ℝ) * (w 2 * w 9)) + ((239 / 320000 : ℝ) * (w 2 * w 10) + ((259 / 320000 : ℝ) * (w 2 * w 11) + (43 / 64000 : ℝ) * (w 2 * w 12)))) + (((211 / 640000 : ℝ) * (w 3 * w 3) + (203 / 320000 : ℝ) * (w 3 * w 4)) + ((211 / 320000 : ℝ) * (w 3 * w 5) + ((183 / 320000 : ℝ) * (w 3 * w 6) + (231 / 320000 : ℝ) * (w 3 * w 7))))) + ((((187 / 320000 : ℝ) * (w 3 * w 8) + (259 / 320000 : ℝ) * (w 3 * w 9)) + ((223 / 320000 : ℝ) * (w 3 * w 10) + ((243 / 320000 : ℝ) * (w 3 * w 11) + (231 / 320000 : ℝ) * (w 3 * w 12)))) + (((259 / 640000 : ℝ) * (w 4 * w 4) + (267 / 320000 : ℝ) * (w 4 * w 5)) + ((207 / 320000 : ℝ) * (w 4 * w 6) + ((223 / 320000 : ℝ) * (w 4 * w 7) + (243 / 320000 : ℝ) * (w 4 * w 8))))))) + ((((((219 / 320000 : ℝ) * (w 4 * w 9) + (43 / 64000 : ℝ) * (w 4 * w 10)) + ((47 / 64000 : ℝ) * (w 4 * w 11) + ((191 / 320000 : ℝ) * (w 4 * w 12) + (62611 / 640000 : ℝ) * (w 5 * w 5)))) + (((43 / 64000 : ℝ) * (w 5 * w 6) + (231 / 320000 : ℝ) * (w 5 * w 7)) + ((187 / 320000 : ℝ) * (w 5 * w 8) + ((39 / 64000 : ℝ) * (w 5 * w 9) + (223 / 320000 : ℝ) * (w 5 * w 10))))) + ((((211 / 320000 : ℝ) * (w 5 * w 11) + (199 / 320000 : ℝ) * (w 5 * w 12)) + ((283 / 640000 : ℝ) * (w 6 * w 6) + ((171 / 320000 : ℝ) * (w 6 * w 7) + (223 / 320000 : ℝ) * (w 6 * w 8)))) + (((167 / 320000 : ℝ) * (w 6 * w 9) + (39 / 64000 : ℝ) * (w 6 * w 10)) + ((43 / 64000 : ℝ) * (w 6 * w 11) + ((203 / 320000 : ℝ) * (w 6 * w 12) + (187 / 640000 : ℝ) * (w 7 * w 7)))))) + (((((239 / 320000 : ℝ) * (w 7 * w 8) + (247 / 320000 : ℝ) * (w 7 * w 9)) + ((179 / 320000 : ℝ) * (w 7 * w 10) + ((199 / 320000 : ℝ) * (w 7 * w 11) + (219 / 320000 : ℝ) * (w 7 * w 12)))) + (((227 / 640000 : ℝ) * (w 8 * w 8) + (203 / 320000 : ℝ) * (w 8 * w 9)) + ((199 / 320000 : ℝ) * (w 8 * w 10) + ((219 / 320000 : ℝ) * (w 8 * w 11) + (239 / 320000 : ℝ) * (w 8 * w 12))))) + ((((243 / 640000 : ℝ) * (w 9 * w 9) + (207 / 320000 : ℝ) * (w 9 * w 10)) + ((39 / 64000 : ℝ) * (w 9 * w 11) + ((43 / 64000 : ℝ) * (w 9 * w 12) + (171 / 640000 : ℝ) * (w 10 * w 10)))) + (((51 / 64000 : ℝ) * (w 10 * w 11) + (211 / 320000 : ℝ) * (w 10 * w 12)) + ((147 / 640000 : ℝ) * (w 11 * w 11) + ((59 / 64000 : ℝ) * (w 11 * w 12) + (187 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h21)) (mul_nonneg (by norm_num) (mul_nonneg h0 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h15)) (mul_nonneg (by norm_num) (mul_nonneg h2 h26)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h32)) (mul_nonneg (by norm_num) (mul_nonneg h5 h14))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h23)) (mul_nonneg (by norm_num) (mul_nonneg h5 h28)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h37)) (mul_nonneg (by norm_num) (mul_nonneg h7 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h26)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h23)) (mul_nonneg (by norm_num) (mul_nonneg h14 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h27)) (mul_nonneg (by norm_num) (mul_nonneg h18 h28)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h31)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h37)) (mul_nonneg (by norm_num) (mul_nonneg h18 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (mul_nonneg (by norm_num) (mul_nonneg h21 h31)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h24 h38)) (mul_nonneg (by norm_num) (mul_nonneg h25 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h26)) (mul_nonneg (by norm_num) (mul_nonneg h26 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h37)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h34)) (mul_nonneg (by norm_num) (mul_nonneg h31 h36))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h38)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h33 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (mul_nonneg (by norm_num) (mul_nonneg h37 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, take119_0, take119_1, take119_2, take119_3, take119_4, take119_5, take119_6, take119_7, take119_8, take119_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take119_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take119_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take119_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take119_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take119_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take119_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take119_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take119_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take119_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take119_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell119
end E128Session82f0.QFull
