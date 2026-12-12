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

def take029_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take029_1 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))
  | _ => 0

def take029_2 (w : W) : W := fun i => match i.val with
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

def take029_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take029_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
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
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | _ => w 12

def take029_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take029_6 (w : W) : W := fun i => match i.val with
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

def take029_7 (w : W) : W := fun i => match i.val with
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

theorem cell029 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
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
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ cut30 w)
    (h39 : 0 ≤ cut31 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f9 w)) + (f19 w + ((-(cut1 w)) + cut31 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have cap0 : ∀ i, 0 ≤ take029_0 w i ∧ take029_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take029_0 w) = mass w / 2 := by
    norm_num [mass, take029_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f5 w)) + (f19 w + (cut0 w + cut30 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have hi1 : 0 ≤ w 11 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have cap1 : ∀ i, 0 ≤ take029_1 w i ∧ take029_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take029_1 w) = mass w / 2 := by
    norm_num [mass, take029_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have hi2 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have cap2 : ∀ i, 0 ≤ take029_2 w i ∧ take029_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take029_2 w) = mass w / 2 := by
    norm_num [mass, take029_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut31 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f5 w + f17 w)) + (f19 w + (cut0 w + cut30 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have cap3 : ∀ i, 0 ≤ take029_3 w i ∧ take029_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take029_3 w) = mass w / 2 := by
    norm_num [mass, take029_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f5 w)) + (f19 w + (cut0 w + cut30 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have cap4 : ∀ i, 0 ≤ take029_4 w i ∧ take029_4 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take029_4 w) = mass w / 2 := by
    norm_num [mass, take029_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f17 w)) + (f19 w + (cut0 w + cut31 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut30 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have cap5 : ∀ i, 0 ≤ take029_5 w i ∧ take029_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass5 : mass (take029_5 w) = mass w / 2 := by
    norm_num [mass, take029_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f5 w + f17 w)) + (f19 w + (cut0 w + cut31 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have hi6 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut30 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have cap6 : ∀ i, 0 ≤ take029_6 w i ∧ take029_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take029_6 w) = mass w / 2 := by
    norm_num [mass, take029_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have hi7 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31] ; ring
  have cap7 : ∀ i, 0 ≤ take029_7 w i ∧ take029_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take029_7 w) = mass w / 2 := by
    norm_num [mass, take029_7] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((7 / 40 : ℝ) * (energy (take029_0 w)) + (23 / 1000 : ℝ) * (energy (take029_1 w))) + ((31 / 250 : ℝ) * (energy (take029_2 w)) + (16 / 125 : ℝ) * (energy (take029_3 w)))) + (((21 / 500 : ℝ) * (energy (take029_4 w)) + (51 / 200 : ℝ) * (energy (take029_5 w))) + ((16 / 125 : ℝ) * (energy (take029_6 w)) + (1 / 8 : ℝ) * (energy (take029_7 w))))) := by
    calc
      0 ≤ ((((((((29 / 1000 : ℝ) * ((w 0) * (cut30 w)) + (7 / 100 : ℝ) * ((w 2) * (f9 w))) + ((13 / 200 : ℝ) * ((w 2) * (cut0 w)) + ((1 / 200 : ℝ) * ((w 3) * (f10 w)) + (1 / 200 : ℝ) * ((w 4) * (f3 w))))) + (((57 / 200 : ℝ) * ((w 4) * (f4 w)) + (301 / 1000 : ℝ) * ((w 4) * (f17 w))) + ((41 / 1000 : ℝ) * ((w 5) * (f19 w)) + ((133 / 1000 : ℝ) * ((w 7) * (cut0 w)) + (34 / 125 : ℝ) * ((w 10) * (f10 w)))))) + ((((241 / 1000 : ℝ) * ((w 10) * (cut0 w)) + (99 / 1000 : ℝ) * ((w 12) * (f16 w))) + ((363 / 500 : ℝ) * ((f1 w) * (f2 w)) + ((19 / 250 : ℝ) * ((f1 w) * (f4 w)) + (12 / 125 : ℝ) * ((f1 w) * (f6 w))))) + (((9 / 100 : ℝ) * ((f1 w) * (f7 w)) + ((33 / 1000 : ℝ) * ((f1 w) * (f12 w)) + (9 / 500 : ℝ) * ((f1 w) * (f16 w)))) + ((44 / 125 : ℝ) * ((f1 w) * (f17 w)) + ((143 / 200 : ℝ) * ((f1 w) * (f19 w)) + (507 / 1000 : ℝ) * ((f1 w) * (cut0 w))))))) + (((((173 / 200 : ℝ) * ((f1 w) * (cut31 w)) + (201 / 500 : ℝ) * ((f2 w) * (f2 w))) + ((563 / 1000 : ℝ) * ((f2 w) * (f8 w)) + ((47 / 100 : ℝ) * ((f2 w) * (f9 w)) + (2 / 25 : ℝ) * ((f2 w) * (f10 w))))) + (((11 / 1000 : ℝ) * ((f2 w) * (f16 w)) + (27 / 100 : ℝ) * ((f2 w) * (f18 w))) + ((191 / 250 : ℝ) * ((f2 w) * (f19 w)) + ((227 / 1000 : ℝ) * ((f2 w) * ((-(cut13 w)))) + (59 / 250 : ℝ) * ((f2 w) * (cut31 w)))))) + ((((3 / 1000 : ℝ) * ((f3 w) * (f16 w)) + (3 / 1000 : ℝ) * ((f3 w) * (f20 w))) + ((261 / 500 : ℝ) * ((f4 w) * (f9 w)) + ((7 / 500 : ℝ) * ((f4 w) * (f10 w)) + (27 / 1000 : ℝ) * ((f5 w) * (f6 w))))) + (((1 / 500 : ℝ) * ((f5 w) * (f9 w)) + ((1 / 50 : ℝ) * ((f5 w) * (f10 w)) + (27 / 1000 : ℝ) * ((f5 w) * (f16 w)))) + ((301 / 1000 : ℝ) * ((f5 w) * (f19 w)) + ((49 / 500 : ℝ) * ((f6 w) * (f8 w)) + (1 / 200 : ℝ) * ((f6 w) * (f18 w)))))))) + ((((((501 / 1000 : ℝ) * ((f6 w) * (f19 w)) + (1 / 200 : ℝ) * ((f6 w) * (cut31 w))) + ((19 / 200 : ℝ) * ((f7 w) * (cut0 w)) + ((31 / 1000 : ℝ) * ((f8 w) * (f12 w)) + (2 / 125 : ℝ) * ((f8 w) * (f16 w))))) + (((13 / 125 : ℝ) * ((f8 w) * (f17 w)) + (21 / 250 : ℝ) * ((f8 w) * (f18 w))) + ((401 / 500 : ℝ) * ((f8 w) * (f19 w)) + ((433 / 1000 : ℝ) * ((f8 w) * (cut0 w)) + (1 / 250 : ℝ) * ((f8 w) * ((-(cut1 w)))))))) + ((((479 / 500 : ℝ) * ((f8 w) * (cut31 w)) + (61 / 250 : ℝ) * ((f9 w) * (f10 w))) + ((17 / 1000 : ℝ) * ((f9 w) * (f14 w)) + ((1 / 200 : ℝ) * ((f9 w) * (f20 w)) + (203 / 1000 : ℝ) * ((f9 w) * (cut0 w))))) + (((1 / 250 : ℝ) * ((f9 w) * ((-(cut13 w)))) + ((1 / 200 : ℝ) * ((f10 w) * (f18 w)) + (53 / 1000 : ℝ) * ((f10 w) * (cut30 w)))) + ((1 / 100 : ℝ) * ((f10 w) * (cut31 w)) + ((1 / 4 : ℝ) * ((f13 w) * (f19 w)) + (9 / 200 : ℝ) * ((f13 w) * (cut30 w))))))) + (((((3 / 125 : ℝ) * ((f16 w) * ((-(cut12 w)))) + (1 / 50 : ℝ) * ((f17 w) * (f17 w))) + ((57 / 250 : ℝ) * ((f17 w) * ((-(cut13 w)))) + ((57 / 500 : ℝ) * ((f18 w) * (f18 w)) + (49 / 200 : ℝ) * ((f18 w) * (f19 w))))) + (((169 / 1000 : ℝ) * ((f18 w) * (cut0 w)) + ((107 / 500 : ℝ) * ((f18 w) * (cut31 w)) + (361 / 1000 : ℝ) * ((f19 w) * (f19 w)))) + ((99 / 500 : ℝ) * ((f19 w) * (cut0 w)) + ((33 / 125 : ℝ) * ((f19 w) * ((-(cut13 w)))) + (411 / 500 : ℝ) * ((f19 w) * (cut30 w)))))) + ((((111 / 500 : ℝ) * ((cut0 w) * ((-(cut13 w)))) + (9 / 1000 : ℝ) * (((-(cut1 w))) * (cut30 w))) + ((2 / 125 : ℝ) * (((-(cut13 w))) * ((-(cut13 w)))) + ((1 / 500 : ℝ) * (((-(cut13 w))) * (cut30 w)) + (109 / 1000 : ℝ) * ((cut30 w) * (cut30 w))))) + (((191 / 500 : ℝ) * ((cut31 w) * (cut31 w)) + ((89 / 64000 : ℝ) * (w 0 * w 0) + (129 / 32000 : ℝ) * (w 0 * w 1))) + ((141 / 32000 : ℝ) * (w 0 * w 2) + ((201 / 32000 : ℝ) * (w 0 * w 3) + (197 / 32000 : ℝ) * (w 0 * w 4)))))))) + (((((((173 / 32000 : ℝ) * (w 0 * w 5) + (173 / 32000 : ℝ) * (w 0 * w 6)) + ((189 / 32000 : ℝ) * (w 0 * w 7) + ((181 / 32000 : ℝ) * (w 0 * w 8) + (121 / 32000 : ℝ) * (w 0 * w 9)))) + (((201 / 32000 : ℝ) * (w 0 * w 10) + (81 / 32000 : ℝ) * (w 0 * w 11)) + ((37 / 6400 : ℝ) * (w 0 * w 12) + ((169 / 64000 : ℝ) * (w 1 * w 1) + (149 / 32000 : ℝ) * (w 1 * w 2))))) + ((((177 / 32000 : ℝ) * (w 1 * w 3) + (173 / 32000 : ℝ) * (w 1 * w 4)) + ((149 / 32000 : ℝ) * (w 1 * w 5) + ((149 / 32000 : ℝ) * (w 1 * w 6) + (197 / 32000 : ℝ) * (w 1 * w 7)))) + (((157 / 32000 : ℝ) * (w 1 * w 8) + ((129 / 32000 : ℝ) * (w 1 * w 9) + (177 / 32000 : ℝ) * (w 1 * w 10))) + ((121 / 32000 : ℝ) * (w 1 * w 11) + ((161 / 32000 : ℝ) * (w 1 * w 12) + (257 / 64000 : ℝ) * (w 2 * w 2)))))) + (((((253 / 32000 : ℝ) * (w 2 * w 3) + (217 / 32000 : ℝ) * (w 2 * w 4)) + ((97 / 32000 : ℝ) * (w 2 * w 5) + ((97 / 32000 : ℝ) * (w 2 * w 6) + (209 / 32000 : ℝ) * (w 2 * w 7)))) + (((137 / 32000 : ℝ) * (w 2 * w 8) + ((41 / 6400 : ℝ) * (w 2 * w 9) + (157 / 32000 : ℝ) * (w 2 * w 10))) + ((133 / 32000 : ℝ) * (w 2 * w 11) + ((109 / 32000 : ℝ) * (w 2 * w 12) + (37 / 12800 : ℝ) * (w 3 * w 3))))) + ((((181 / 32000 : ℝ) * (w 3 * w 4) + (1 / 256 : ℝ) * (w 3 * w 5)) + ((1 / 256 : ℝ) * (w 3 * w 6) + ((173 / 32000 : ℝ) * (w 3 * w 7) + (133 / 32000 : ℝ) * (w 3 * w 8)))) + (((201 / 32000 : ℝ) * (w 3 * w 9) + ((121 / 32000 : ℝ) * (w 3 * w 10) + (161 / 32000 : ℝ) * (w 3 * w 11))) + ((137 / 32000 : ℝ) * (w 3 * w 12) + ((177 / 64000 : ℝ) * (w 4 * w 4) + (121 / 32000 : ℝ) * (w 4 * w 5))))))) + ((((((121 / 32000 : ℝ) * (w 4 * w 6) + (201 / 32000 : ℝ) * (w 4 * w 7)) + ((97 / 32000 : ℝ) * (w 4 * w 8) + ((197 / 32000 : ℝ) * (w 4 * w 9) + (117 / 32000 : ℝ) * (w 4 * w 10)))) + (((189 / 32000 : ℝ) * (w 4 * w 11) + (101 / 32000 : ℝ) * (w 4 * w 12)) + ((193 / 64000 : ℝ) * (w 5 * w 5) + ((161 / 32000 : ℝ) * (w 5 * w 6) + (29 / 6400 : ℝ) * (w 5 * w 7))))) + ((((137 / 32000 : ℝ) * (w 5 * w 8) + (141 / 32000 : ℝ) * (w 5 * w 9)) + ((189 / 32000 : ℝ) * (w 5 * w 10) + ((197 / 32000 : ℝ) * (w 5 * w 11) + (173 / 32000 : ℝ) * (w 5 * w 12)))) + (((193 / 64000 : ℝ) * (w 6 * w 6) + ((29 / 6400 : ℝ) * (w 6 * w 7) + (169 / 32000 : ℝ) * (w 6 * w 8))) + ((141 / 32000 : ℝ) * (w 6 * w 9) + ((157 / 32000 : ℝ) * (w 6 * w 10) + (197 / 32000 : ℝ) * (w 6 * w 11)))))) + (((((173 / 32000 : ℝ) * (w 6 * w 12) + (161 / 64000 : ℝ) * (w 7 * w 7)) + ((121 / 32000 : ℝ) * (w 7 * w 8) + ((189 / 32000 : ℝ) * (w 7 * w 9) + (141 / 32000 : ℝ) * (w 7 * w 10)))) + (((149 / 32000 : ℝ) * (w 7 * w 11) + ((157 / 32000 : ℝ) * (w 7 * w 12) + (209 / 64000 : ℝ) * (w 8 * w 8))) + ((149 / 32000 : ℝ) * (w 8 * w 9) + ((33 / 6400 : ℝ) * (w 8 * w 10) + (173 / 32000 : ℝ) * (w 8 * w 11))))) + ((((181 / 32000 : ℝ) * (w 8 * w 12) + (153 / 64000 : ℝ) * (w 9 * w 9)) + ((169 / 32000 : ℝ) * (w 9 * w 10) + ((113 / 32000 : ℝ) * (w 9 * w 11) + (153 / 32000 : ℝ) * (w 9 * w 12)))) + (((121 / 64000 : ℝ) * (w 10 * w 10) + ((9 / 1280 : ℝ) * (w 10 * w 11) + (21 / 6400 : ℝ) * (w 10 * w 12))) + ((73 / 64000 : ℝ) * (w 11 * w 11) + ((209 / 32000 : ℝ) * (w 11 * w 12) + (153 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h38)) (mul_nonneg (by norm_num) (mul_nonneg h2 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h23)) (mul_nonneg (by norm_num) (mul_nonneg h4 h16))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h17)) (mul_nonneg (by norm_num) (mul_nonneg h4 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h34)) (mul_nonneg (by norm_num) (mul_nonneg h10 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h34)) (mul_nonneg (by norm_num) (mul_nonneg h12 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h17)) (mul_nonneg (by norm_num) (mul_nonneg h14 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h25)) (mul_nonneg (by norm_num) (mul_nonneg h14 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (mul_nonneg (by norm_num) (mul_nonneg h14 h34))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h39)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h29)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h31)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (mul_nonneg (by norm_num) (mul_nonneg h21 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h30)) (mul_nonneg (by norm_num) (mul_nonneg h21 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h34)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (mul_nonneg (by norm_num) (mul_nonneg h22 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h32)) (mul_nonneg (by norm_num) (mul_nonneg h26 h38))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (mul_nonneg (by norm_num) (mul_nonneg h30 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h31)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h39)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h37)) (mul_nonneg (by norm_num) (mul_nonneg h35 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h38)) (mul_nonneg (by norm_num) (mul_nonneg h38 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, take029_0, take029_1, take029_2, take029_3, take029_4, take029_5, take029_6, take029_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take029_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take029_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take029_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take029_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take029_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take029_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take029_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take029_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell029
end E128Session82f0.QFull
