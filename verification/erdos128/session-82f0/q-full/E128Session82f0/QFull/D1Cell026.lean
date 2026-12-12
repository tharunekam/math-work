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

def take026_0 (w : W) : W := fun i => match i.val with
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
  | 11 => 0
  | _ => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))

def take026_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take026_2 (w : W) : W := fun i => match i.val with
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

def take026_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))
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

def take026_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take026_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take026_6 (w : W) : W := fun i => match i.val with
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
  | 10 => w 10
  | 11 => w 11
  | _ => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))

def take026_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take026_8 (w : W) : W := fun i => match i.val with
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

def take026_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take026_10 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take026_11 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take026_12 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take026_13 (w : W) : W := fun i => match i.val with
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

theorem cell026 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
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
    (_h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (_h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (h38 : 0 ≤ (-(cut14 w)))
    (h39 : 0 ≤ (-(cut20 w)))
    (h40 : 0 ≤ cut21 w)
    (h41 : 0 ≤ (-(cut22 w)))
    (h42 : 0 ≤ (-(cut23 w)))
    (h43 : 0 ≤ (-(cut25 w)))
    (h44 : 0 ≤ (-(cut26 w)))
    (h45 : 0 ≤ (-(cut27 w)))
    (h46 : 0 ≤ (-(cut28 w)))
    (h47 : 0 ≤ cut29 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap0 : ∀ i, 0 ≤ take026_0 w i ∧ take026_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take026_0 w) = mass w / 2 := by
    norm_num [mass, take026_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f17 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap1 : ∀ i, 0 ≤ take026_1 w i ∧ take026_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take026_1 w) = mass w / 2 := by
    norm_num [mass, take026_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap2 : ∀ i, 0 ≤ take026_2 w i ∧ take026_2 w i ≤ w i := by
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
  have mass2 : mass (take026_2 w) = mass w / 2 := by
    norm_num [mass, take026_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut25 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap3 : ∀ i, 0 ≤ take026_3 w i ∧ take026_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
  have mass3 : mass (take026_3 w) = mass w / 2 := by
    norm_num [mass, take026_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut29 w + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap4 : ∀ i, 0 ≤ take026_4 w i ∧ take026_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take026_4 w) = mass w / 2 := by
    norm_num [mass, take026_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut20 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap5 : ∀ i, 0 ≤ take026_5 w i ∧ take026_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take026_5 w) = mass w / 2 := by
    norm_num [mass, take026_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi6 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut26 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap6 : ∀ i, 0 ≤ take026_6 w i ∧ take026_6 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
  have mass6 : mass (take026_6 w) = mass w / 2 := by
    norm_num [mass, take026_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + (w 4 + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi7 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap7 : ∀ i, 0 ≤ take026_7 w i ∧ take026_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take026_7 w) = mass w / 2 := by
    norm_num [mass, take026_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi8 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap8 : ∀ i, 0 ≤ take026_8 w i ∧ take026_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take026_8 w) = mass w / 2 := by
    norm_num [mass, take026_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut20 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi9 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap9 : ∀ i, 0 ≤ take026_9 w i ∧ take026_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take026_9 w) = mass w / 2 := by
    norm_num [mass, take026_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut23 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi10 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut29 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap10 : ∀ i, 0 ≤ take026_10 w i ∧ take026_10 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take026_10 w) = mass w / 2 := by
    norm_num [mass, take026_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi11 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f17 w)) + (cut0 w + (cut13 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap11 : ∀ i, 0 ≤ take026_11 w i ∧ take026_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take026_11 w) = mass w / 2 := by
    norm_num [mass, take026_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi12 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap12 : ∀ i, 0 ≤ take026_12 w i ∧ take026_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take026_12 w) = mass w / 2 := by
    norm_num [mass, take026_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi13 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap13 : ∀ i, 0 ≤ take026_13 w i ∧ take026_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass13 : mass (take026_13 w) = mass w / 2 := by
    norm_num [mass, take026_13] ; ring
  have square0 : 0 ≤ (217 / 200000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + (-(w 2)))) + ((-3) * (w 3) + (4 * (w 4) + w 6))) + (((-2) * (w 7) + (w 8 + 2 * (w 9))) + ((-(w 10)) + ((-2) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (737 / 1000000 : ℝ) * (((((2 * (w 0) + (-(w 2))) + ((-2) * (w 3) + 3 * (w 4))) + ((w 6 + (-(w 7))) + (2 * (w 9) + ((-(w 10)) + (-2) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (541 / 1000000 : ℝ) * (((((2 * (w 0) + ((-2) * (w 1) + 3 * (w 2))) + ((-4) * (w 3) + ((-(w 5)) + w 6))) + ((4 * (w 7) + ((-6) * (w 8) + (-4) * (w 9))) + (w 10 + (w 11 + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (503 / 1000000 : ℝ) * (((((3 * (w 0) + ((-2) * (w 1) + 4 * (w 2))) + ((-5) * (w 3) + ((-(w 5)) + 2 * (w 6)))) + ((6 * (w 7) + ((-8) * (w 8) + (-6) * (w 9))) + (w 10 + (w 11 + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (47 / 125000 : ℝ) * (((((2 * (w 0) + ((-6) * (w 1) + 3 * (w 2))) + ((-6) * (w 3) + ((-4) * (w 4) + (-3) * (w 5)))) + ((3 * (w 6) + ((-(w 7)) + 8 * (w 9))) + (8 * (w 10) + (2 * (w 11) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (983 / 1000000 : ℝ) * (((((3 * (w 0) + w 1) + (w 2 + ((-3) * (w 3) + 6 * (w 4)))) + (((-(w 5)) + (w 6 + (-(w 8)))) + ((-3) * (w 9) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (139 / 500000 : ℝ) * (((((5 * (w 0) + (w 1 + 5 * (w 2))) + ((-6) * (w 3) + ((-2) * (w 4) + (-8) * (w 5)))) + ((2 * (w 6) + (2 * (w 7) + 7 * (w 8))) + ((4 * (w 9) + 8 * (w 10)) + ((-3) * (w 11) + (-7) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((106323 / 1000000 : ℝ) * (energy (take026_0 w)) + ((5307 / 250000 : ℝ) * (energy (take026_1 w)) + (3173 / 250000 : ℝ) * (energy (take026_2 w)))) + (((54961 / 1000000 : ℝ) * (energy (take026_3 w)) + (13379 / 250000 : ℝ) * (energy (take026_4 w))) + ((72427 / 1000000 : ℝ) * (energy (take026_5 w)) + (111273 / 1000000 : ℝ) * (energy (take026_6 w))))) + (((5719 / 1000000 : ℝ) * (energy (take026_7 w)) + ((126287 / 1000000 : ℝ) * (energy (take026_8 w)) + (66999 / 500000 : ℝ) * (energy (take026_9 w)))) + (((679 / 250000 : ℝ) * (energy (take026_10 w)) + (1343 / 31250 : ℝ) * (energy (take026_11 w))) + ((2689 / 40000 : ℝ) * (energy (take026_12 w)) + (188659 / 1000000 : ℝ) * (energy (take026_13 w)))))) := by
    calc
      0 ≤ ((((((((116657 / 1000000 : ℝ) * ((w 1) * (f2 w)) + (49451 / 500000 : ℝ) * ((w 1) * ((-(cut23 w))))) + ((6149 / 500000 : ℝ) * ((w 4) * (f10 w)) + ((3491 / 250000 : ℝ) * ((w 4) * (cut13 w)) + (12583 / 1000000 : ℝ) * ((w 4) * (cut29 w))))) + (((85889 / 500000 : ℝ) * ((w 6) * (f1 w)) + (2611 / 31250 : ℝ) * ((w 6) * (f4 w))) + ((8429 / 500000 : ℝ) * ((w 6) * (f6 w)) + ((33957 / 250000 : ℝ) * ((w 6) * (cut0 w)) + (71891 / 1000000 : ℝ) * ((w 6) * ((-(cut1 w)))))))) + ((((4301 / 1000000 : ℝ) * ((w 6) * ((-(cut14 w)))) + (16441 / 200000 : ℝ) * ((w 6) * (cut21 w))) + ((23009 / 1000000 : ℝ) * ((w 6) * ((-(cut28 w)))) + ((48517 / 500000 : ℝ) * ((w 7) * (f2 w)) + (36643 / 500000 : ℝ) * ((w 8) * (f2 w))))) + (((74039 / 1000000 : ℝ) * ((w 10) * (f17 w)) + ((33659 / 1000000 : ℝ) * ((w 10) * ((-(cut14 w)))) + (8661 / 125000 : ℝ) * ((w 10) * ((-(cut27 w)))))) + ((25277 / 1000000 : ℝ) * ((f0 w) * (f10 w)) + ((75197 / 1000000 : ℝ) * ((f0 w) * (f20 w)) + (87779 / 1000000 : ℝ) * ((f0 w) * (cut0 w))))))) + (((((23597 / 200000 : ℝ) * ((f1 w) * (f2 w)) + (13841 / 1000000 : ℝ) * ((f1 w) * (cut13 w))) + ((6477 / 100000 : ℝ) * ((f1 w) * ((-(cut27 w)))) + ((195657 / 1000000 : ℝ) * ((f2 w) * (f3 w)) + (57151 / 1000000 : ℝ) * ((f2 w) * (f4 w))))) + (((209327 / 1000000 : ℝ) * ((f2 w) * (f17 w)) + (169809 / 1000000 : ℝ) * ((f2 w) * (f19 w))) + ((64761 / 500000 : ℝ) * ((f2 w) * (f20 w)) + ((26277 / 1000000 : ℝ) * ((f2 w) * ((-(cut14 w)))) + (137111 / 1000000 : ℝ) * ((f2 w) * ((-(cut20 w)))))))) + ((((1983 / 200000 : ℝ) * ((f2 w) * ((-(cut26 w)))) + (14473 / 100000 : ℝ) * ((f2 w) * (cut29 w))) + ((89549 / 500000 : ℝ) * ((f4 w) * (f9 w)) + ((8121 / 500000 : ℝ) * ((f4 w) * (f10 w)) + (261509 / 1000000 : ℝ) * ((f4 w) * (f20 w))))) + (((1813 / 40000 : ℝ) * ((f4 w) * (cut0 w)) + ((22373 / 1000000 : ℝ) * ((f4 w) * ((-(cut22 w)))) + (88403 / 1000000 : ℝ) * ((f4 w) * (cut29 w)))) + ((47139 / 1000000 : ℝ) * ((f6 w) * (f20 w)) + ((144499 / 1000000 : ℝ) * ((f6 w) * (cut13 w)) + (117 / 5000 : ℝ) * ((f7 w) * (f10 w)))))))) + ((((((17387 / 250000 : ℝ) * ((f7 w) * (cut29 w)) + (25923 / 500000 : ℝ) * ((f8 w) * (f19 w))) + ((46513 / 500000 : ℝ) * ((f8 w) * (cut29 w)) + ((31 / 20000 : ℝ) * ((f9 w) * (f15 w)) + (48049 / 1000000 : ℝ) * ((f9 w) * (f20 w))))) + (((113149 / 1000000 : ℝ) * ((f9 w) * (cut13 w)) + (85641 / 1000000 : ℝ) * ((f9 w) * ((-(cut25 w))))) + ((23251 / 500000 : ℝ) * ((f10 w) * (f10 w)) + ((433 / 125000 : ℝ) * ((f12 w) * (f15 w)) + (172419 / 1000000 : ℝ) * ((f12 w) * (f17 w)))))) + ((((203 / 125000 : ℝ) * ((f13 w) * ((-(cut27 w)))) + (51783 / 1000000 : ℝ) * ((f14 w) * ((-(cut1 w))))) + ((38593 / 1000000 : ℝ) * ((f14 w) * ((-(cut23 w)))) + ((3759 / 62500 : ℝ) * ((f15 w) * ((-(cut23 w)))) + (64299 / 500000 : ℝ) * ((f17 w) * (f17 w))))) + (((150377 / 500000 : ℝ) * ((f17 w) * (f19 w)) + ((119343 / 1000000 : ℝ) * ((f19 w) * ((-(cut1 w)))) + (24363 / 1000000 : ℝ) * ((f19 w) * ((-(cut27 w)))))) + ((3847 / 200000 : ℝ) * ((f20 w) * ((-(cut1 w)))) + ((13701 / 250000 : ℝ) * ((f20 w) * ((-(cut20 w)))) + (10117 / 500000 : ℝ) * ((cut0 w) * ((-(cut20 w))))))))) + (((((43077 / 1000000 : ℝ) * ((cut0 w) * ((-(cut27 w)))) + (129 / 25000 : ℝ) * (((-(cut1 w))) * (cut29 w))) + ((33957 / 1000000 : ℝ) * ((cut13 w) * (cut13 w)) + ((51261 / 1000000 : ℝ) * (((-(cut22 w))) * ((-(cut25 w)))) + (13483 / 100000 : ℝ) * (((-(cut23 w))) * ((-(cut27 w))))))) + (((1129 / 1000000 : ℝ) * (((-(cut27 w))) * ((-(cut28 w)))) + (239501 / 1000000 : ℝ) * (((-(cut27 w))) * (cut29 w))) + ((217 / 200000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + (-(w 2)))) + ((-3) * (w 3) + (4 * (w 4) + w 6))) + (((-2) * (w 7) + (w 8 + 2 * (w 9))) + ((-(w 10)) + ((-2) * (w 11) + w 12))))) ^ 2) + ((737 / 1000000 : ℝ) * (((((2 * (w 0) + (-(w 2))) + ((-2) * (w 3) + 3 * (w 4))) + ((w 6 + (-(w 7))) + (2 * (w 9) + ((-(w 10)) + (-2) * (w 11)))))) ^ 2) + (541 / 1000000 : ℝ) * (((((2 * (w 0) + ((-2) * (w 1) + 3 * (w 2))) + ((-4) * (w 3) + ((-(w 5)) + w 6))) + ((4 * (w 7) + ((-6) * (w 8) + (-4) * (w 9))) + (w 10 + (w 11 + 3 * (w 12)))))) ^ 2))))) + ((((503 / 1000000 : ℝ) * (((((3 * (w 0) + ((-2) * (w 1) + 4 * (w 2))) + ((-5) * (w 3) + ((-(w 5)) + 2 * (w 6)))) + ((6 * (w 7) + ((-8) * (w 8) + (-6) * (w 9))) + (w 10 + (w 11 + 4 * (w 12)))))) ^ 2) + (47 / 125000 : ℝ) * (((((2 * (w 0) + ((-6) * (w 1) + 3 * (w 2))) + ((-6) * (w 3) + ((-4) * (w 4) + (-3) * (w 5)))) + ((3 * (w 6) + ((-(w 7)) + 8 * (w 9))) + (8 * (w 10) + (2 * (w 11) + (-6) * (w 12)))))) ^ 2)) + ((983 / 1000000 : ℝ) * (((((3 * (w 0) + w 1) + (w 2 + ((-3) * (w 3) + 6 * (w 4)))) + (((-(w 5)) + (w 6 + (-(w 8)))) + ((-3) * (w 9) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) + ((139 / 500000 : ℝ) * (((((5 * (w 0) + (w 1 + 5 * (w 2))) + ((-6) * (w 3) + ((-2) * (w 4) + (-8) * (w 5)))) + ((2 * (w 6) + (2 * (w 7) + 7 * (w 8))) + ((4 * (w 9) + 8 * (w 10)) + ((-3) * (w 11) + (-7) * (w 12)))))) ^ 2) + (3621 / 64000000 : ℝ) * (w 0 * w 0)))) + (((3641 / 32000000 : ℝ) * (w 0 * w 1) + ((3629 / 32000000 : ℝ) * (w 0 * w 2) + (4037 / 32000000 : ℝ) * (w 0 * w 3))) + ((4101 / 32000000 : ℝ) * (w 0 * w 4) + ((4549 / 32000000 : ℝ) * (w 0 * w 5) + (3817 / 32000000 : ℝ) * (w 0 * w 6)))))))) + (((((((4021 / 32000000 : ℝ) * (w 0 * w 7) + (2621 / 32000000 : ℝ) * (w 0 * w 8)) + ((3097 / 32000000 : ℝ) * (w 0 * w 9) + ((3101 / 32000000 : ℝ) * (w 0 * w 10) + (837 / 6400000 : ℝ) * (w 0 * w 11)))) + (((4797 / 32000000 : ℝ) * (w 0 * w 12) + (809 / 12800000 : ℝ) * (w 1 * w 1)) + ((3521 / 32000000 : ℝ) * (w 1 * w 2) + ((4217 / 32000000 : ℝ) * (w 1 * w 3) + (773 / 6400000 : ℝ) * (w 1 * w 4))))) + ((((4089 / 32000000 : ℝ) * (w 1 * w 5) + (3709 / 32000000 : ℝ) * (w 1 * w 6)) + ((3529 / 32000000 : ℝ) * (w 1 * w 7) + ((829 / 6400000 : ℝ) * (w 1 * w 8) + (3949 / 32000000 : ℝ) * (w 1 * w 9)))) + (((3569 / 32000000 : ℝ) * (w 1 * w 10) + ((3853 / 32000000 : ℝ) * (w 1 * w 11) + (153 / 1280000 : ℝ) * (w 1 * w 12))) + ((3701 / 64000000 : ℝ) * (w 2 * w 2) + ((3917 / 32000000 : ℝ) * (w 2 * w 3) + (3981 / 32000000 : ℝ) * (w 2 * w 4)))))) + (((((4557 / 32000000 : ℝ) * (w 2 * w 5) + (3857 / 32000000 : ℝ) * (w 2 * w 6)) + ((33 / 256000 : ℝ) * (w 2 * w 7) + ((481 / 6400000 : ℝ) * (w 2 * w 8) + (2913 / 32000000 : ℝ) * (w 2 * w 9)))) + (((3173 / 32000000 : ℝ) * (w 2 * w 10) + (4289 / 32000000 : ℝ) * (w 2 * w 11)) + ((4933 / 32000000 : ℝ) * (w 2 * w 12) + ((3813 / 64000000 : ℝ) * (w 3 * w 3) + (3493 / 32000000 : ℝ) * (w 3 * w 4))))) + ((((3077 / 32000000 : ℝ) * (w 3 * w 5) + (3849 / 32000000 : ℝ) * (w 3 * w 6)) + ((689 / 6400000 : ℝ) * (w 3 * w 7) + ((5597 / 32000000 : ℝ) * (w 3 * w 8) + (4921 / 32000000 : ℝ) * (w 3 * w 9)))) + (((4669 / 32000000 : ℝ) * (w 3 * w 10) + ((3417 / 32000000 : ℝ) * (w 3 * w 11) + (2589 / 32000000 : ℝ) * (w 3 * w 12))) + ((801 / 12800000 : ℝ) * (w 4 * w 4) + ((3557 / 32000000 : ℝ) * (w 4 * w 5) + (3977 / 32000000 : ℝ) * (w 4 * w 6))))))) + ((((((3893 / 32000000 : ℝ) * (w 4 * w 7) + (33 / 256000 : ℝ) * (w 4 * w 8)) + ((3929 / 32000000 : ℝ) * (w 4 * w 9) + ((33 / 256000 : ℝ) * (w 4 * w 10) + (3673 / 32000000 : ℝ) * (w 4 * w 11)))) + (((3709 / 32000000 : ℝ) * (w 4 * w 12) + (2597 / 64000000 : ℝ) * (w 5 * w 5)) + ((821 / 6400000 : ℝ) * (w 5 * w 6) + ((4053 / 32000000 : ℝ) * (w 5 * w 7) + (5181 / 32000000 : ℝ) * (w 5 * w 8))))) + ((((4633 / 32000000 : ℝ) * (w 5 * w 9) + (1017 / 6400000 : ℝ) * (w 5 * w 10)) + ((3353 / 32000000 : ℝ) * (w 5 * w 11) + ((2621 / 32000000 : ℝ) * (w 5 * w 12) + (777 / 12800000 : ℝ) * (w 6 * w 6)))) + (((3993 / 32000000 : ℝ) * (w 6 * w 7) + ((653 / 6400000 : ℝ) * (w 6 * w 8) + (3421 / 32000000 : ℝ) * (w 6 * w 9))) + ((717 / 6400000 : ℝ) * (w 6 * w 10) + ((4029 / 32000000 : ℝ) * (w 6 * w 11) + (4289 / 32000000 : ℝ) * (w 6 * w 12)))))) + (((((4549 / 64000000 : ℝ) * (w 7 * w 7) + (2509 / 32000000 : ℝ) * (w 7 * w 8)) + ((2889 / 32000000 : ℝ) * (w 7 * w 9) + ((3693 / 32000000 : ℝ) * (w 7 * w 10) + (4137 / 32000000 : ℝ) * (w 7 * w 11)))) + (((937 / 6400000 : ℝ) * (w 7 * w 12) + (4309 / 64000000 : ℝ) * (w 8 * w 8)) + ((4337 / 32000000 : ℝ) * (w 8 * w 9) + ((497 / 6400000 : ℝ) * (w 8 * w 10) + (829 / 6400000 : ℝ) * (w 8 * w 11))))) + ((((817 / 6400000 : ℝ) * (w 8 * w 12) + (4429 / 64000000 : ℝ) * (w 9 * w 9)) + ((3153 / 32000000 : ℝ) * (w 9 * w 10) + ((3981 / 32000000 : ℝ) * (w 9 * w 11) + (153 / 1280000 : ℝ) * (w 9 * w 12)))) + (((2709 / 64000000 : ℝ) * (w 10 * w 10) + ((4401 / 32000000 : ℝ) * (w 10 * w 11) + (5013 / 32000000 : ℝ) * (w 10 * w 12))) + ((149 / 2560000 : ℝ) * (w 11 * w 11) + ((3441 / 32000000 : ℝ) * (w 11 * w 12) + (657 / 12800000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h15)) (mul_nonneg (by norm_num) (mul_nonneg h1 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h37)) (mul_nonneg (by norm_num) (mul_nonneg h4 h47))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (mul_nonneg (by norm_num) (mul_nonneg h6 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h34)) (mul_nonneg (by norm_num) (mul_nonneg h6 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h38)) (mul_nonneg (by norm_num) (mul_nonneg h6 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h15)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h38)) (mul_nonneg (by norm_num) (mul_nonneg h10 h45)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h34))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (mul_nonneg (by norm_num) (mul_nonneg h15 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h41)) (mul_nonneg (by norm_num) (mul_nonneg h17 h47)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (mul_nonneg (by norm_num) (mul_nonneg h20 h23)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h47)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h28)) (mul_nonneg (by norm_num) (mul_nonneg h22 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h37)) (mul_nonneg (by norm_num) (mul_nonneg h22 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h25 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h45)) (mul_nonneg (by norm_num) (mul_nonneg h27 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h42)) (mul_nonneg (by norm_num) (mul_nonneg h30 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h45)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h34 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h45)) (mul_nonneg (by norm_num) (mul_nonneg h35 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h43)) (mul_nonneg (by norm_num) (mul_nonneg h42 h45))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h45 h46)) (mul_nonneg (by norm_num) (mul_nonneg h45 h47))) (add_nonneg square0 (add_nonneg square1 square2)))) (add_nonneg (add_nonneg (add_nonneg square3 square4) (add_nonneg square5 (add_nonneg square6 (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29, take026_0, take026_1, take026_2, take026_3, take026_4, take026_5, take026_6, take026_7, take026_8, take026_9, take026_10, take026_11, take026_12, take026_13] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take026_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take026_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take026_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take026_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take026_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take026_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take026_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take026_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take026_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take026_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take026_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take026_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take026_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take026_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13]
#print axioms cell026
end E128Session82f0.QFull
