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

def take024_0 (w : W) : W := fun i => match i.val with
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

def take024_1 (w : W) : W := fun i => match i.val with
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

def take024_2 (w : W) : W := fun i => match i.val with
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

def take024_3 (w : W) : W := fun i => match i.val with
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

def take024_4 (w : W) : W := fun i => match i.val with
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

def take024_5 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 1 => w 1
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

def take024_6 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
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
  | _ => 0

def take024_7 (w : W) : W := fun i => match i.val with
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

def take024_8 (w : W) : W := fun i => match i.val with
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

def take024_9 (w : W) : W := fun i => match i.val with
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

def take024_10 (w : W) : W := fun i => match i.val with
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

def take024_11 (w : W) : W := fun i => match i.val with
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

def take024_12 (w : W) : W := fun i => match i.val with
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

def take024_13 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take024_14 (w : W) : W := fun i => match i.val with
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

def take024_15 (w : W) : W := fun i => match i.val with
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

def take024_16 (w : W) : W := fun i => match i.val with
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

theorem cell024 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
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
    (_h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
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
    (_h42 : 0 ≤ (-(cut23 w)))
    (h43 : 0 ≤ (-(cut25 w)))
    (h44 : 0 ≤ (-(cut26 w)))
    (h45 : 0 ≤ cut27 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f17 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap0 : ∀ i, 0 ≤ take024_0 w i ∧ take024_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take024_0 w) = mass w / 2 := by
    norm_num [mass, take024_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi1 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap1 : ∀ i, 0 ≤ take024_1 w i ∧ take024_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take024_1 w) = mass w / 2 := by
    norm_num [mass, take024_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut25 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap2 : ∀ i, 0 ≤ take024_2 w i ∧ take024_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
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
  have mass2 : mass (take024_2 w) = mass w / 2 := by
    norm_num [mass, take024_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi3 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut20 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap3 : ∀ i, 0 ≤ take024_3 w i ∧ take024_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take024_3 w) = mass w / 2 := by
    norm_num [mass, take024_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (cut27 w + (w 1 + w 4)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi4 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut26 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap4 : ∀ i, 0 ≤ take024_4 w i ∧ take024_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
  have mass4 : mass (take024_4 w) = mass w / 2 := by
    norm_num [mass, take024_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 1 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (cut27 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f17 w) + (f19 w + (cut0 w + (-(cut22 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap5 : ∀ i, 0 ≤ take024_5 w i ∧ take024_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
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
  have mass5 : mass (take024_5 w) = mass w / 2 := by
    norm_num [mass, take024_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (cut27 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi6 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap6 : ∀ i, 0 ≤ take024_6 w i ∧ take024_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass6 : mass (take024_6 w) = mass w / 2 := by
    norm_num [mass, take024_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (cut27 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi7 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap7 : ∀ i, 0 ≤ take024_7 w i ∧ take024_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
  have mass7 : mass (take024_7 w) = mass w / 2 := by
    norm_num [mass, take024_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + (w 4 + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi8 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap8 : ∀ i, 0 ≤ take024_8 w i ∧ take024_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take024_8 w) = mass w / 2 := by
    norm_num [mass, take024_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi9 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap9 : ∀ i, 0 ≤ take024_9 w i ∧ take024_9 w i ≤ w i := by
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
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take024_9 w) = mass w / 2 := by
    norm_num [mass, take024_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi10 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap10 : ∀ i, 0 ≤ take024_10 w i ∧ take024_10 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take024_10 w) = mass w / 2 := by
    norm_num [mass, take024_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut20 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi11 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap11 : ∀ i, 0 ≤ take024_11 w i ∧ take024_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take024_11 w) = mass w / 2 := by
    norm_num [mass, take024_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi12 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((5 / 3 : ℝ) * (f2 w) + (1 / 3 : ℝ) * (f4 w)) + ((1 / 3 : ℝ) * (f8 w) + ((1 / 3 : ℝ) * (f9 w) + (2 / 3 : ℝ) * (f10 w)))) + (((2 / 3 : ℝ) * (f17 w) + (1 / 3 : ℝ) * (f20 w)) + ((2 / 3 : ℝ) * (cut0 w) + ((1 / 3 : ℝ) * (cut27 w) + (1 / 3 : ℝ) * (w 4))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap12 : ∀ i, 0 ≤ take024_12 w i ∧ take024_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take024_12 w) = mass w / 2 := by
    norm_num [mass, take024_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi13 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f17 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap13 : ∀ i, 0 ≤ take024_13 w i ∧ take024_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass13 : mass (take024_13 w) = mass w / 2 := by
    norm_num [mass, take024_13] ; ring
  have lo14 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi14 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap14 : ∀ i, 0 ≤ take024_14 w i ∧ take024_14 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo14, sub_nonneg.mp hi14⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass14 : mass (take024_14 w) = mass w / 2 := by
    norm_num [mass, take024_14] ; ring
  have lo15 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (cut0 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi15 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f19 w)) + ((-(cut1 w)) + (cut27 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap15 : ∀ i, 0 ≤ take024_15 w i ∧ take024_15 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo15, sub_nonneg.mp hi15⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass15 : mass (take024_15 w) = mass w / 2 := by
    norm_num [mass, take024_15] ; ring
  have lo16 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have hi16 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f19 w)) + ((-(cut1 w)) + (cut13 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27] ; ring
  have cap16 : ∀ i, 0 ≤ take024_16 w i ∧ take024_16 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo16, sub_nonneg.mp hi16⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass16 : mass (take024_16 w) = mass w / 2 := by
    norm_num [mass, take024_16] ; ring
  have square0 : 0 ≤ (799 / 1000000 : ℝ) * (((((3 * (w 0) + ((-4) * (w 1) + 4 * (w 2))) + ((-6) * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + ((2 * (w 6) + (5 * (w 7) + (-8) * (w 8))) + (((-4) * (w 9) + 3 * (w 10)) + (3 * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (201 / 250000 : ℝ) * (((((2 * (w 2) + (-2) * (w 3)) + ((-(w 4)) + ((-2) * (w 5) + w 6))) + ((3 * (w 8) + 3 * (w 9)) + (6 * (w 10) + ((-(w 11)) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (1823 / 1000000 : ℝ) * ((((w 2 + ((-(w 3)) + (-(w 5)))) + ((w 8 + w 9) + (2 * (w 10) + (-(w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (333 / 1000000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + (-2) * (w 2))) + ((-(w 3)) + (4 * (w 4) + (-(w 5))))) + (((-3) * (w 7) + (w 8 + 2 * (w 9))) + ((-(w 10)) + ((-2) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (21 / 62500 : ℝ) * (((((5 * (w 0) + (-(w 1))) + (5 * (w 2) + (w 3 + (-5) * (w 5)))) + (((-(w 6)) + ((-6) * (w 7) + 2 * (w 8))) + ((-(w 10)) + ((-8) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (86907 / 1000000 : ℝ) * ((((w 0 + (w 2 + (-(w 5)))) + ((-(w 7)) + ((-(w 11)) + w 12)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (1587 / 500000 : ℝ) * (((((w 0 + (-2) * (w 2)) + (w 3 + 3 * (w 4))) + ((w 5 + (-2) * (w 7)) + ((-2) * (w 10) + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (19 / 1000000 : ℝ) * (((((3 * (w 0) + (-4) * (w 2)) + (2 * (w 3) + 6 * (w 4))) + ((2 * (w 5) + (-4) * (w 7)) + ((-3) * (w 10) + ((-(w 11)) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (643 / 1000000 : ℝ) * (((((2 * (w 0) + (-2) * (w 2)) + ((-4) * (w 5) + (w 6 + (-2) * (w 7)))) + ((7 * (w 8) + 6 * (w 9)) + ((-(w 10)) + (3 * (w 11) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((((14127 / 200000 : ℝ) * (energy (take024_0 w)) + (3667 / 125000 : ℝ) * (energy (take024_1 w))) + ((32111 / 1000000 : ℝ) * (energy (take024_2 w)) + (105423 / 1000000 : ℝ) * (energy (take024_3 w)))) + (((68829 / 500000 : ℝ) * (energy (take024_4 w)) + (213 / 250000 : ℝ) * (energy (take024_5 w))) + ((113 / 31250 : ℝ) * (energy (take024_6 w)) + (1459 / 100000 : ℝ) * (energy (take024_7 w))))) + ((((1909 / 1000000 : ℝ) * (energy (take024_8 w)) + (124307 / 1000000 : ℝ) * (energy (take024_9 w))) + ((17207 / 500000 : ℝ) * (energy (take024_10 w)) + (129879 / 1000000 : ℝ) * (energy (take024_11 w)))) + (((45693 / 500000 : ℝ) * (energy (take024_12 w)) + (3 / 3125 : ℝ) * (energy (take024_13 w))) + ((67843 / 1000000 : ℝ) * (energy (take024_14 w)) + ((2327 / 250000 : ℝ) * (energy (take024_15 w)) + (145773 / 1000000 : ℝ) * (energy (take024_16 w))))))) := by
    calc
      0 ≤ ((((((((29991 / 250000 : ℝ) * ((w 0) * (f2 w)) + (33 / 100 : ℝ) * ((w 1) * (f2 w))) + ((126311 / 500000 : ℝ) * ((w 1) * (f6 w)) + ((130321 / 1000000 : ℝ) * ((w 1) * (f10 w)) + (155723 / 500000 : ℝ) * ((w 1) * (f19 w))))) + (((631 / 1000000 : ℝ) * ((w 1) * (cut0 w)) + (107269 / 1000000 : ℝ) * ((w 1) * (cut21 w))) + ((66881 / 500000 : ℝ) * ((w 1) * (cut27 w)) + ((13919 / 1000000 : ℝ) * ((w 4) * (f10 w)) + (29999 / 1000000 : ℝ) * ((w 4) * (f12 w)))))) + ((((1767 / 500000 : ℝ) * ((w 4) * (f16 w)) + (4643 / 250000 : ℝ) * ((w 4) * ((-(cut22 w))))) + ((30187 / 500000 : ℝ) * ((w 4) * (cut27 w)) + ((218329 / 1000000 : ℝ) * ((w 6) * (f1 w)) + (17959 / 1000000 : ℝ) * ((w 6) * (f6 w))))) + (((2863 / 31250 : ℝ) * ((w 6) * (f10 w)) + (5621 / 100000 : ℝ) * ((w 6) * (f13 w))) + ((46729 / 500000 : ℝ) * ((w 6) * (f18 w)) + ((67161 / 1000000 : ℝ) * ((w 6) * ((-(cut1 w)))) + (173 / 2500 : ℝ) * ((w 6) * (cut21 w))))))) + (((((1909 / 200000 : ℝ) * ((w 6) * ((-(cut26 w)))) + (2017 / 25000 : ℝ) * ((w 6) * (cut27 w))) + ((250317 / 1000000 : ℝ) * ((w 8) * (f2 w)) + ((1077 / 50000 : ℝ) * ((w 10) * (f7 w)) + (40491 / 250000 : ℝ) * ((w 10) * (f17 w))))) + (((25077 / 1000000 : ℝ) * ((w 10) * ((-(cut1 w)))) + (211109 / 1000000 : ℝ) * ((f0 w) * (f2 w))) + ((79627 / 500000 : ℝ) * ((f0 w) * (f10 w)) + ((1123 / 31250 : ℝ) * ((f0 w) * (f20 w)) + (136021 / 1000000 : ℝ) * ((f0 w) * (cut0 w)))))) + ((((104729 / 500000 : ℝ) * ((f2 w) * (f4 w)) + (8311 / 1000000 : ℝ) * ((f2 w) * (f8 w))) + ((21553 / 1000000 : ℝ) * ((f2 w) * (f15 w)) + ((62677 / 500000 : ℝ) * ((f2 w) * (f16 w)) + (29651 / 1000000 : ℝ) * ((f2 w) * (f19 w))))) + (((11641 / 100000 : ℝ) * ((f2 w) * (f20 w)) + ((1503 / 50000 : ℝ) * ((f2 w) * (cut13 w)) + (174789 / 1000000 : ℝ) * ((f2 w) * ((-(cut14 w)))))) + ((115617 / 500000 : ℝ) * ((f2 w) * ((-(cut20 w)))) + ((129979 / 1000000 : ℝ) * ((f4 w) * (f9 w)) + (2793 / 100000 : ℝ) * ((f4 w) * (f10 w)))))))) + ((((((202951 / 1000000 : ℝ) * ((f4 w) * (f20 w)) + (20523 / 500000 : ℝ) * ((f4 w) * (cut0 w))) + ((19123 / 250000 : ℝ) * ((f4 w) * ((-(cut22 w)))) + ((15697 / 1000000 : ℝ) * ((f7 w) * (f9 w)) + (11913 / 1000000 : ℝ) * ((f7 w) * (f12 w))))) + (((33503 / 1000000 : ℝ) * ((f7 w) * (cut0 w)) + (1189 / 1000000 : ℝ) * ((f8 w) * (f12 w))) + ((7 / 62500 : ℝ) * ((f8 w) * (f19 w)) + ((2583 / 40000 : ℝ) * ((f9 w) * (f20 w)) + (19537 / 1000000 : ℝ) * ((f9 w) * ((-(cut25 w)))))))) + ((((3733 / 200000 : ℝ) * ((f9 w) * (cut27 w)) + (589 / 50000 : ℝ) * ((f10 w) * (f12 w))) + ((101649 / 1000000 : ℝ) * ((f12 w) * (f17 w)) + ((18263 / 1000000 : ℝ) * ((f12 w) * (cut0 w)) + (72423 / 1000000 : ℝ) * ((f12 w) * ((-(cut1 w))))))) + (((46511 / 1000000 : ℝ) * ((f15 w) * ((-(cut22 w)))) + (34109 / 250000 : ℝ) * ((f17 w) * (f17 w))) + ((31999 / 125000 : ℝ) * ((f17 w) * (f19 w)) + ((220809 / 1000000 : ℝ) * ((f19 w) * ((-(cut1 w)))) + (17861 / 1000000 : ℝ) * ((f20 w) * ((-(cut1 w))))))))) + (((((33361 / 500000 : ℝ) * ((f20 w) * ((-(cut20 w)))) + (4259 / 500000 : ℝ) * ((cut0 w) * ((-(cut1 w))))) + ((16789 / 1000000 : ℝ) * ((cut0 w) * ((-(cut20 w)))) + ((11679 / 500000 : ℝ) * ((cut13 w) * (cut27 w)) + (799 / 1000000 : ℝ) * (((((3 * (w 0) + ((-4) * (w 1) + 4 * (w 2))) + ((-6) * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + ((2 * (w 6) + (5 * (w 7) + (-8) * (w 8))) + (((-4) * (w 9) + 3 * (w 10)) + (3 * (w 11) + w 12))))) ^ 2)))) + (((201 / 250000 : ℝ) * (((((2 * (w 2) + (-2) * (w 3)) + ((-(w 4)) + ((-2) * (w 5) + w 6))) + ((3 * (w 8) + 3 * (w 9)) + (6 * (w 10) + ((-(w 11)) + (-3) * (w 12)))))) ^ 2) + (1823 / 1000000 : ℝ) * ((((w 2 + ((-(w 3)) + (-(w 5)))) + ((w 8 + w 9) + (2 * (w 10) + (-(w 12)))))) ^ 2)) + ((333 / 1000000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + (-2) * (w 2))) + ((-(w 3)) + (4 * (w 4) + (-(w 5))))) + (((-3) * (w 7) + (w 8 + 2 * (w 9))) + ((-(w 10)) + ((-2) * (w 11) + w 12))))) ^ 2) + ((21 / 62500 : ℝ) * (((((5 * (w 0) + (-(w 1))) + (5 * (w 2) + (w 3 + (-5) * (w 5)))) + (((-(w 6)) + ((-6) * (w 7) + 2 * (w 8))) + ((-(w 10)) + ((-8) * (w 11) + 8 * (w 12)))))) ^ 2) + (86907 / 1000000 : ℝ) * ((((w 0 + (w 2 + (-(w 5)))) + ((-(w 7)) + ((-(w 11)) + w 12)))) ^ 2))))) + ((((1587 / 500000 : ℝ) * (((((w 0 + (-2) * (w 2)) + (w 3 + 3 * (w 4))) + ((w 5 + (-2) * (w 7)) + ((-2) * (w 10) + ((-(w 11)) + w 12))))) ^ 2) + (19 / 1000000 : ℝ) * (((((3 * (w 0) + (-4) * (w 2)) + (2 * (w 3) + 6 * (w 4))) + ((2 * (w 5) + (-4) * (w 7)) + ((-3) * (w 10) + ((-(w 11)) + 2 * (w 12)))))) ^ 2)) + ((643 / 1000000 : ℝ) * (((((2 * (w 0) + (-2) * (w 2)) + ((-4) * (w 5) + (w 6 + (-2) * (w 7)))) + ((7 * (w 8) + 6 * (w 9)) + ((-(w 10)) + (3 * (w 11) + (-8) * (w 12)))))) ^ 2) + ((3989 / 64000000 : ℝ) * (w 0 * w 0) + (4457 / 32000000 : ℝ) * (w 0 * w 1)))) + (((869 / 6400000 : ℝ) * (w 0 * w 2) + ((981 / 6400000 : ℝ) * (w 0 * w 3) + (4021 / 32000000 : ℝ) * (w 0 * w 4))) + ((4113 / 32000000 : ℝ) * (w 0 * w 5) + ((797 / 6400000 : ℝ) * (w 0 * w 6) + (29 / 256000 : ℝ) * (w 0 * w 7)))))))) + (((((((4781 / 32000000 : ℝ) * (w 0 * w 8) + (861 / 6400000 : ℝ) * (w 0 * w 9)) + ((3961 / 32000000 : ℝ) * (w 0 * w 10) + ((3661 / 32000000 : ℝ) * (w 0 * w 11) + (4549 / 32000000 : ℝ) * (w 0 * w 12)))) + (((3773 / 64000000 : ℝ) * (w 1 * w 1) + (4397 / 32000000 : ℝ) * (w 1 * w 2)) + ((3677 / 32000000 : ℝ) * (w 1 * w 3) + ((853 / 6400000 : ℝ) * (w 1 * w 4) + (4069 / 32000000 : ℝ) * (w 1 * w 5))))) + ((((4421 / 32000000 : ℝ) * (w 1 * w 6) + (4637 / 32000000 : ℝ) * (w 1 * w 7)) + ((3457 / 32000000 : ℝ) * (w 1 * w 8) + ((3941 / 32000000 : ℝ) * (w 1 * w 9) + (4461 / 32000000 : ℝ) * (w 1 * w 10)))) + (((4513 / 32000000 : ℝ) * (w 1 * w 11) + (4153 / 32000000 : ℝ) * (w 1 * w 12)) + ((4381 / 64000000 : ℝ) * (w 2 * w 2) + ((181 / 1280000 : ℝ) * (w 2 * w 3) + (837 / 6400000 : ℝ) * (w 2 * w 4)))))) + (((((753 / 6400000 : ℝ) * (w 2 * w 5) + (4021 / 32000000 : ℝ) * (w 2 * w 6)) + ((3373 / 32000000 : ℝ) * (w 2 * w 7) + ((5233 / 32000000 : ℝ) * (w 2 * w 8) + (4789 / 32000000 : ℝ) * (w 2 * w 9)))) + (((4317 / 32000000 : ℝ) * (w 2 * w 10) + (3249 / 32000000 : ℝ) * (w 2 * w 11)) + ((4521 / 32000000 : ℝ) * (w 2 * w 12) + ((3581 / 64000000 : ℝ) * (w 3 * w 3) + (4361 / 32000000 : ℝ) * (w 3 * w 4))))) + ((((4037 / 32000000 : ℝ) * (w 3 * w 5) + (4389 / 32000000 : ℝ) * (w 3 * w 6)) + ((4573 / 32000000 : ℝ) * (w 3 * w 7) + ((3073 / 32000000 : ℝ) * (w 3 * w 8) + (3557 / 32000000 : ℝ) * (w 3 * w 9)))) + (((4109 / 32000000 : ℝ) * (w 3 * w 10) + ((4417 / 32000000 : ℝ) * (w 3 * w 11) + (4697 / 32000000 : ℝ) * (w 3 * w 12))) + ((4181 / 64000000 : ℝ) * (w 4 * w 4) + ((4529 / 32000000 : ℝ) * (w 4 * w 5) + (4273 / 32000000 : ℝ) * (w 4 * w 6))))))) + ((((((4457 / 32000000 : ℝ) * (w 4 * w 7) + (3821 / 32000000 : ℝ) * (w 4 * w 8)) + ((3793 / 32000000 : ℝ) * (w 4 * w 9) + ((4057 / 32000000 : ℝ) * (w 4 * w 10) + (4429 / 32000000 : ℝ) * (w 4 * w 11)))) + (((4293 / 32000000 : ℝ) * (w 4 * w 12) + (4749 / 64000000 : ℝ) * (w 5 * w 5)) + ((4301 / 32000000 : ℝ) * (w 5 * w 6) + ((4773 / 32000000 : ℝ) * (w 5 * w 7) + (3433 / 32000000 : ℝ) * (w 5 * w 8))))) + ((((149 / 1280000 : ℝ) * (w 5 * w 9) + (3957 / 32000000 : ℝ) * (w 5 * w 10)) + ((4841 / 32000000 : ℝ) * (w 5 * w 11) + ((4129 / 32000000 : ℝ) * (w 5 * w 12) + (4173 / 64000000 : ℝ) * (w 6 * w 6)))) + (((4101 / 32000000 : ℝ) * (w 6 * w 7) + ((4649 / 32000000 : ℝ) * (w 6 * w 8) + (4493 / 32000000 : ℝ) * (w 6 * w 9))) + ((4277 / 32000000 : ℝ) * (w 6 * w 10) + ((4169 / 32000000 : ℝ) * (w 6 * w 11) + (3937 / 32000000 : ℝ) * (w 6 * w 12)))))) + (((((4157 / 64000000 : ℝ) * (w 7 * w 7) + (4897 / 32000000 : ℝ) * (w 7 * w 8)) + ((4709 / 32000000 : ℝ) * (w 7 * w 9) + ((4077 / 32000000 : ℝ) * (w 7 * w 10) + (4449 / 32000000 : ℝ) * (w 7 * w 11)))) + (((3481 / 32000000 : ℝ) * (w 7 * w 12) + (3397 / 64000000 : ℝ) * (w 8 * w 8)) + ((3977 / 32000000 : ℝ) * (w 8 * w 9) + ((5233 / 32000000 : ℝ) * (w 8 * w 10) + (4549 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((3997 / 32000000 : ℝ) * (w 8 * w 12) + (4237 / 64000000 : ℝ) * (w 9 * w 9)) + ((1009 / 6400000 : ℝ) * (w 9 * w 10) + ((4617 / 32000000 : ℝ) * (w 9 * w 11) + (3681 / 32000000 : ℝ) * (w 9 * w 12)))) + (((5213 / 64000000 : ℝ) * (w 10 * w 10) + ((3889 / 32000000 : ℝ) * (w 10 * w 11) + (3497 / 32000000 : ℝ) * (w 10 * w 12))) + ((4933 / 64000000 : ℝ) * (w 11 * w 11) + ((633 / 6400000 : ℝ) * (w 11 * w 12) + (5813 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h1 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h23)) (mul_nonneg (by norm_num) (mul_nonneg h1 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h34)) (mul_nonneg (by norm_num) (mul_nonneg h1 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h23)) (mul_nonneg (by norm_num) (mul_nonneg h4 h25)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h29)) (mul_nonneg (by norm_num) (mul_nonneg h4 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (mul_nonneg (by norm_num) (mul_nonneg h6 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h23)) (mul_nonneg (by norm_num) (mul_nonneg h6 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (mul_nonneg (by norm_num) (mul_nonneg h6 h40))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h44)) (mul_nonneg (by norm_num) (mul_nonneg h6 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h20)) (mul_nonneg (by norm_num) (mul_nonneg h10 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h35)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (mul_nonneg (by norm_num) (mul_nonneg h15 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (mul_nonneg (by norm_num) (mul_nonneg h17 h23)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (mul_nonneg (by norm_num) (mul_nonneg h17 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h22)) (mul_nonneg (by norm_num) (mul_nonneg h20 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h34)) (mul_nonneg (by norm_num) (mul_nonneg h21 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h45)) (mul_nonneg (by norm_num) (mul_nonneg h23 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h34)) (mul_nonneg (by norm_num) (mul_nonneg h25 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h41)) (mul_nonneg (by norm_num) (mul_nonneg h30 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h45)) square0))) (add_nonneg (add_nonneg square1 square2) (add_nonneg square3 (add_nonneg square4 square5)))) (add_nonneg (add_nonneg (add_nonneg square6 square7) (add_nonneg square8 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, take024_0, take024_1, take024_2, take024_3, take024_4, take024_5, take024_6, take024_7, take024_8, take024_9, take024_10, take024_11, take024_12, take024_13, take024_14, take024_15, take024_16] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take024_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take024_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take024_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take024_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take024_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take024_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take024_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take024_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take024_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take024_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take024_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take024_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take024_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take024_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  have bad14 : (mass w)^2 / 25 < energy (take024_14 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap14, mass14, h⟩)
  have bad15 : (mass w)^2 / 25 < energy (take024_15 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap15, mass15, h⟩)
  have bad16 : (mass w)^2 / 25 < energy (take024_16 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap16, mass16, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14, bad15, bad16]
#print axioms cell024
end E128Session82f0.QFull
