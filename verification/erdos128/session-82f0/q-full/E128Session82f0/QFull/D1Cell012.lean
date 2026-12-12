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

def take012_0 (w : W) : W := fun i => match i.val with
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

def take012_1 (w : W) : W := fun i => match i.val with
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

def take012_2 (w : W) : W := fun i => match i.val with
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

def take012_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take012_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take012_5 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))
  | _ => w 12

def take012_6 (w : W) : W := fun i => match i.val with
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

def take012_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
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

def take012_8 (w : W) : W := fun i => match i.val with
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

def take012_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take012_10 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + (w 6 + w 8)) + (w 10 + (w 11 + w 12)))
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
  | 11 => w 11
  | _ => w 12

theorem cell012 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (h38 : 0 ≤ cut14 w)
    (h39 : 0 ≤ cut15 w)
    (h40 : 0 ≤ cut16 w)
    (h41 : 0 ≤ cut17 w)
    (h42 : 0 ≤ cut18 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi0 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((f8 w + f10 w) + (2 * (f19 w) + cut0 w)) + (((-(cut1 w)) + cut13 w) + (2 * (cut15 w) + cut18 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap0 : ∀ i, 0 ≤ take012_0 w i ∧ take012_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take012_0 w) = mass w / 2 := by
    norm_num [mass, take012_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap1 : ∀ i, 0 ≤ take012_1 w i ∧ take012_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take012_1 w) = mass w / 2 := by
    norm_num [mass, take012_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f8 w + (f10 w + f12 w)) + (f19 w + (cut15 w + cut18 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap2 : ∀ i, 0 ≤ take012_2 w i ∧ take012_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take012_2 w) = mass w / 2 := by
    norm_num [mass, take012_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f10 w + 2 * (f19 w))) + ((-(cut1 w)) + (cut13 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap3 : ∀ i, 0 ≤ take012_3 w i ∧ take012_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take012_3 w) = mass w / 2 := by
    norm_num [mass, take012_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12))) := by
    calc
      0 ≤ cut18 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi4 : 0 ≤ w 8 - (mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f0 w + f6 w) + (f8 w + f17 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap4 : ∀ i, 0 ≤ take012_4 w i ∧ take012_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take012_4 w) = mass w / 2 := by
    norm_num [mass, take012_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12))) := by
    calc
      0 ≤ cut18 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f0 w + f4 w) + (f9 w + f15 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap5 : ∀ i, 0 ≤ take012_5 w i ∧ take012_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take012_5 w) = mass w / 2 := by
    norm_num [mass, take012_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (cut0 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi6 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (cut18 w + w 12) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap6 : ∀ i, 0 ≤ take012_6 w i ∧ take012_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take012_6 w) = mass w / 2 := by
    norm_num [mass, take012_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f4 w + (f8 w + f10 w)) + (f19 w + (cut15 w + cut18 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap7 : ∀ i, 0 ≤ take012_7 w i ∧ take012_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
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
  have mass7 : mass (take012_7 w) = mass w / 2 := by
    norm_num [mass, take012_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi8 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (((f2 w + (1 / 2 : ℝ) * (f8 w)) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f19 w))) + (((1 / 2 : ℝ) * ((-(cut1 w))) + (1 / 2 : ℝ) * (cut13 w)) + ((1 / 2 : ℝ) * (cut17 w) + ((1 / 2 : ℝ) * (cut18 w) + (1 / 16 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap8 : ∀ i, 0 ≤ take012_8 w i ∧ take012_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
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
  have mass8 : mass (take012_8 w) = mass w / 2 := by
    norm_num [mass, take012_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi9 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f9 w)) + (f19 w + ((-(cut1 w)) + cut14 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap9 : ∀ i, 0 ≤ take012_9 w i ∧ take012_9 w i ≤ w i := by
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
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take012_9 w) = mass w / 2 := by
    norm_num [mass, take012_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 8)) + (w 10 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f8 w + (f9 w + f17 w)) + (f19 w + (cut14 w + cut18 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have hi10 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + (w 6 + w 8)) + (w 10 + (w 11 + w 12)))) := by
    calc
      0 ≤ (((-(cut12 w)) + cut13 w) + (cut18 w + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18] ; ring
  have cap10 : ∀ i, 0 ≤ take012_10 w i ∧ take012_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take012_10 w) = mass w / 2 := by
    norm_num [mass, take012_10] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((93 / 1000 : ℝ) * (energy (take012_0 w)) + (53 / 500 : ℝ) * (energy (take012_1 w))) + ((59 / 1000 : ℝ) * (energy (take012_2 w)) + ((13 / 1000 : ℝ) * (energy (take012_3 w)) + (11 / 500 : ℝ) * (energy (take012_4 w))))) + (((3 / 250 : ℝ) * (energy (take012_5 w)) + ((37 / 200 : ℝ) * (energy (take012_6 w)) + (1 / 20 : ℝ) * (energy (take012_7 w)))) + ((1 / 4 : ℝ) * (energy (take012_8 w)) + ((41 / 500 : ℝ) * (energy (take012_9 w)) + (16 / 125 : ℝ) * (energy (take012_10 w)))))) := by
    calc
      0 ≤ ((((((((79 / 500 : ℝ) * ((w 1) * (f4 w)) + (49 / 250 : ℝ) * ((w 1) * (f5 w))) + ((201 / 1000 : ℝ) * ((w 6) * (f4 w)) + ((539 / 1000 : ℝ) * ((w 6) * (cut18 w)) + (11 / 200 : ℝ) * ((f0 w) * (f2 w))))) + (((51 / 500 : ℝ) * ((f0 w) * (f9 w)) + (1131 / 1000 : ℝ) * ((f0 w) * (f17 w))) + ((33 / 125 : ℝ) * ((f0 w) * (f19 w)) + ((3 / 500 : ℝ) * ((f0 w) * (cut13 w)) + (587 / 500 : ℝ) * ((f0 w) * (cut14 w)))))) + ((((13 / 500 : ℝ) * ((f0 w) * (cut16 w)) + (47 / 200 : ℝ) * ((f0 w) * (cut18 w))) + ((37 / 1000 : ℝ) * ((f1 w) * (f7 w)) + ((57 / 250 : ℝ) * ((f1 w) * (cut14 w)) + (257 / 1000 : ℝ) * ((f1 w) * (cut15 w))))) + (((297 / 1000 : ℝ) * ((f1 w) * (cut18 w)) + (21 / 500 : ℝ) * ((f2 w) * (f2 w))) + ((69 / 500 : ℝ) * ((f2 w) * (f8 w)) + ((223 / 1000 : ℝ) * ((f2 w) * (f10 w)) + (247 / 1000 : ℝ) * ((f2 w) * ((-(cut1 w))))))))) + (((((231 / 500 : ℝ) * ((f2 w) * (cut17 w)) + (7 / 250 : ℝ) * ((f4 w) * (f8 w))) + ((983 / 1000 : ℝ) * ((f4 w) * (f9 w)) + ((1103 / 1000 : ℝ) * ((f4 w) * (f17 w)) + (143 / 500 : ℝ) * ((f4 w) * (f19 w))))) + (((573 / 500 : ℝ) * ((f4 w) * (cut14 w)) + (731 / 1000 : ℝ) * ((f4 w) * (cut18 w))) + ((723 / 1000 : ℝ) * ((f5 w) * (f8 w)) + ((173 / 500 : ℝ) * ((f5 w) * (f17 w)) + (3 / 200 : ℝ) * ((f5 w) * (cut13 w)))))) + ((((39 / 200 : ℝ) * ((f5 w) * (cut14 w)) + (731 / 1000 : ℝ) * ((f5 w) * (cut18 w))) + ((37 / 200 : ℝ) * ((f6 w) * (f17 w)) + ((31 / 200 : ℝ) * ((f6 w) * (f19 w)) + (187 / 1000 : ℝ) * ((f6 w) * (cut13 w))))) + (((27 / 200 : ℝ) * ((f6 w) * (cut14 w)) + ((11 / 250 : ℝ) * ((f6 w) * (cut15 w)) + (47 / 125 : ℝ) * ((f7 w) * (f9 w)))) + ((7 / 40 : ℝ) * ((f7 w) * (f10 w)) + ((7 / 125 : ℝ) * ((f7 w) * ((-(cut1 w)))) + (561 / 1000 : ℝ) * ((f8 w) * (f10 w)))))))) + ((((((269 / 500 : ℝ) * ((f8 w) * ((-(cut1 w)))) + (177 / 1000 : ℝ) * ((f8 w) * (cut15 w))) + ((267 / 500 : ℝ) * ((f8 w) * (cut17 w)) + ((67 / 1000 : ℝ) * ((f9 w) * (f10 w)) + (59 / 1000 : ℝ) * ((f9 w) * (cut13 w))))) + (((107 / 500 : ℝ) * ((f9 w) * (cut14 w)) + (29 / 200 : ℝ) * ((f9 w) * (cut15 w))) + ((267 / 500 : ℝ) * ((f9 w) * (cut16 w)) + ((47 / 200 : ℝ) * ((f9 w) * (cut17 w)) + (39 / 1000 : ℝ) * ((f9 w) * (cut18 w)))))) + ((((371 / 1000 : ℝ) * ((f10 w) * (f19 w)) + (119 / 1000 : ℝ) * ((f14 w) * ((-(cut1 w))))) + ((37 / 500 : ℝ) * ((f15 w) * (f15 w)) + ((209 / 500 : ℝ) * ((f15 w) * (cut15 w)) + (481 / 1000 : ℝ) * ((f17 w) * ((-(cut12 w))))))) + (((111 / 500 : ℝ) * ((f17 w) * (cut18 w)) + (7 / 20 : ℝ) * ((f18 w) * (cut15 w))) + ((529 / 1000 : ℝ) * ((f19 w) * (f19 w)) + ((219 / 500 : ℝ) * ((f19 w) * ((-(cut1 w)))) + (33 / 200 : ℝ) * ((f19 w) * (cut17 w))))))) + (((((3 / 125 : ℝ) * ((f20 w) * (cut15 w)) + (31 / 1000 : ℝ) * (((-(cut12 w))) * (cut14 w))) + ((107 / 500 : ℝ) * ((cut13 w) * (cut15 w)) + ((7 / 500 : ℝ) * ((cut13 w) * (cut16 w)) + (19 / 1000 : ℝ) * ((cut13 w) * (cut17 w))))) + (((19 / 250 : ℝ) * ((cut14 w) * (cut17 w)) + (51 / 500 : ℝ) * ((cut15 w) * (cut18 w))) + ((1 / 250 : ℝ) * ((cut16 w) * (cut16 w)) + ((7 / 200 : ℝ) * ((cut16 w) * (cut17 w)) + (67 / 200 : ℝ) * ((cut16 w) * (cut18 w)))))) + ((((1 / 250 : ℝ) * ((cut17 w) * (cut17 w)) + (29 / 250 : ℝ) * ((cut17 w) * (cut18 w))) + ((151 / 32000 : ℝ) * (w 0 * w 0) + ((7 / 640 : ℝ) * (w 0 * w 1) + (159 / 16000 : ℝ) * (w 0 * w 2)))) + (((33 / 3200 : ℝ) * (w 0 * w 3) + ((177 / 16000 : ℝ) * (w 0 * w 4) + (183 / 16000 : ℝ) * (w 0 * w 5))) + ((181 / 16000 : ℝ) * (w 0 * w 6) + ((167 / 16000 : ℝ) * (w 0 * w 7) + (33 / 3200 : ℝ) * (w 0 * w 8)))))))) + (((((((169 / 16000 : ℝ) * (w 0 * w 9) + (171 / 16000 : ℝ) * (w 0 * w 10)) + ((191 / 16000 : ℝ) * (w 0 * w 11) + ((31 / 3200 : ℝ) * (w 0 * w 12) + (167 / 32000 : ℝ) * (w 1 * w 1)))) + (((167 / 16000 : ℝ) * (w 1 * w 2) + (173 / 16000 : ℝ) * (w 1 * w 3)) + ((169 / 16000 : ℝ) * (w 1 * w 4) + ((7 / 640 : ℝ) * (w 1 * w 5) + (189 / 16000 : ℝ) * (w 1 * w 6))))) + ((((143 / 16000 : ℝ) * (w 1 * w 7) + (173 / 16000 : ℝ) * (w 1 * w 8)) + ((161 / 16000 : ℝ) * (w 1 * w 9) + ((163 / 16000 : ℝ) * (w 1 * w 10) + (183 / 16000 : ℝ) * (w 1 * w 11)))) + (((179 / 16000 : ℝ) * (w 1 * w 12) + (199 / 32000 : ℝ) * (w 2 * w 2)) + ((189 / 16000 : ℝ) * (w 2 * w 3) + ((37 / 3200 : ℝ) * (w 2 * w 4) + (159 / 16000 : ℝ) * (w 2 * w 5)))))) + (((((173 / 16000 : ℝ) * (w 2 * w 6) + (191 / 16000 : ℝ) * (w 2 * w 7)) + ((173 / 16000 : ℝ) * (w 2 * w 8) + ((193 / 16000 : ℝ) * (w 2 * w 9) + (179 / 16000 : ℝ) * (w 2 * w 10)))) + (((151 / 16000 : ℝ) * (w 2 * w 11) + (179 / 16000 : ℝ) * (w 2 * w 12)) + ((179 / 32000 : ℝ) * (w 3 * w 3) + ((191 / 16000 : ℝ) * (w 3 * w 4) + (33 / 3200 : ℝ) * (w 3 * w 5))))) + ((((179 / 16000 : ℝ) * (w 3 * w 6) + (197 / 16000 : ℝ) * (w 3 * w 7)) + ((179 / 16000 : ℝ) * (w 3 * w 8) + ((183 / 16000 : ℝ) * (w 3 * w 9) + (169 / 16000 : ℝ) * (w 3 * w 10)))) + (((157 / 16000 : ℝ) * (w 3 * w 11) + ((169 / 16000 : ℝ) * (w 3 * w 12) + (203 / 32000 : ℝ) * (w 4 * w 4))) + ((161 / 16000 : ℝ) * (w 4 * w 5) + ((159 / 16000 : ℝ) * (w 4 * w 6) + (177 / 16000 : ℝ) * (w 4 * w 7))))))) + ((((((7 / 640 : ℝ) * (w 4 * w 8) + (179 / 16000 : ℝ) * (w 4 * w 9)) + ((33 / 3200 : ℝ) * (w 4 * w 10) + ((153 / 16000 : ℝ) * (w 4 * w 11) + (181 / 16000 : ℝ) * (w 4 * w 12)))) + (((183 / 32000 : ℝ) * (w 5 * w 5) + (33 / 3200 : ℝ) * (w 5 * w 6)) + ((167 / 16000 : ℝ) * (w 5 * w 7) + ((181 / 16000 : ℝ) * (w 5 * w 8) + (153 / 16000 : ℝ) * (w 5 * w 9))))) + ((((187 / 16000 : ℝ) * (w 5 * w 10) + (159 / 16000 : ℝ) * (w 5 * w 11)) + ((187 / 16000 : ℝ) * (w 5 * w 12) + ((147 / 32000 : ℝ) * (w 6 * w 6) + (33 / 3200 : ℝ) * (w 6 * w 7)))) + (((147 / 16000 : ℝ) * (w 6 * w 8) + (183 / 16000 : ℝ) * (w 6 * w 9)) + ((169 / 16000 : ℝ) * (w 6 * w 10) + ((173 / 16000 : ℝ) * (w 6 * w 11) + (169 / 16000 : ℝ) * (w 6 * w 12)))))) + (((((183 / 32000 : ℝ) * (w 7 * w 7) + (181 / 16000 : ℝ) * (w 7 * w 8)) + ((37 / 3200 : ℝ) * (w 7 * w 9) + ((171 / 16000 : ℝ) * (w 7 * w 10) + (159 / 16000 : ℝ) * (w 7 * w 11)))) + (((171 / 16000 : ℝ) * (w 7 * w 12) + (147 / 32000 : ℝ) * (w 8 * w 8)) + ((183 / 16000 : ℝ) * (w 8 * w 9) + ((169 / 16000 : ℝ) * (w 8 * w 10) + (173 / 16000 : ℝ) * (w 8 * w 11))))) + ((((153 / 16000 : ℝ) * (w 8 * w 12) + (187 / 32000 : ℝ) * (w 9 * w 9)) + ((157 / 16000 : ℝ) * (w 9 * w 10) + ((161 / 16000 : ℝ) * (w 9 * w 11) + (173 / 16000 : ℝ) * (w 9 * w 12)))) + (((191 / 32000 : ℝ) * (w 10 * w 10) + ((147 / 16000 : ℝ) * (w 10 * w 11) + (191 / 16000 : ℝ) * (w 10 * w 12))) + ((199 / 32000 : ℝ) * (w 11 * w 11) + ((179 / 16000 : ℝ) * (w 11 * w 12) + (159 / 32000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h17)) (mul_nonneg (by norm_num) (mul_nonneg h1 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h42)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h22)) (mul_nonneg (by norm_num) (mul_nonneg h13 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h37)) (mul_nonneg (by norm_num) (mul_nonneg h13 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h40)) (mul_nonneg (by norm_num) (mul_nonneg h13 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h38)) (mul_nonneg (by norm_num) (mul_nonneg h14 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h42)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (mul_nonneg (by norm_num) (mul_nonneg h17 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h38)) (mul_nonneg (by norm_num) (mul_nonneg h17 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h30)) (mul_nonneg (by norm_num) (mul_nonneg h18 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h38)) (mul_nonneg (by norm_num) (mul_nonneg h18 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h39)) (mul_nonneg (by norm_num) (mul_nonneg h20 h22)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h23)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (mul_nonneg (by norm_num) (mul_nonneg h22 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h38)) (mul_nonneg (by norm_num) (mul_nonneg h22 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h41)) (mul_nonneg (by norm_num) (mul_nonneg h22 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h27 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h39)) (mul_nonneg (by norm_num) (mul_nonneg h30 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h42)) (mul_nonneg (by norm_num) (mul_nonneg h31 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h36 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h40)) (mul_nonneg (by norm_num) (mul_nonneg h37 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h41)) (mul_nonneg (by norm_num) (mul_nonneg h39 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) (mul_nonneg (by norm_num) (mul_nonneg h40 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h41)) (mul_nonneg (by norm_num) (mul_nonneg h41 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, take012_0, take012_1, take012_2, take012_3, take012_4, take012_5, take012_6, take012_7, take012_8, take012_9, take012_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take012_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take012_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take012_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take012_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take012_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take012_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take012_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take012_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take012_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take012_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take012_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell012
end E128Session82f0.QFull
