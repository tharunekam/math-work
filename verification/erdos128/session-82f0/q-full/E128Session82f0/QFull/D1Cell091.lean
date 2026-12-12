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

def take091_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))
  | 11 => w 11
  | _ => 0

def take091_1 (w : W) : W := fun i => match i.val with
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

def take091_2 (w : W) : W := fun i => match i.val with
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
  | 10 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))
  | 11 => 0
  | _ => w 12

def take091_3 (w : W) : W := fun i => match i.val with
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

def take091_4 (w : W) : W := fun i => match i.val with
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

def take091_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take091_6 (w : W) : W := fun i => match i.val with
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

theorem cell091 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ (-(cut0 w)))
    (_h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (_h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ cut92 w)
    (_h43 : 0 ≤ (-(cut93 w)))
    (h44 : 0 ≤ cut94 w)
    (h45 : 0 ≤ cut95 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut94 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have hi0 : 0 ≤ w 10 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have cap0 : ∀ i, 0 ≤ take091_0 w i ∧ take091_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take091_0 w) = mass w / 2 := by
    norm_num [mass, take091_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have hi1 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have cap1 : ∀ i, 0 ≤ take091_1 w i ∧ take091_1 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take091_1 w) = mass w / 2 := by
    norm_num [mass, take091_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have hi2 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut94 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have cap2 : ∀ i, 0 ≤ take091_2 w i ∧ take091_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take091_2 w) = mass w / 2 := by
    norm_num [mass, take091_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have cap3 : ∀ i, 0 ≤ take091_3 w i ∧ take091_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take091_3 w) = mass w / 2 := by
    norm_num [mass, take091_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have cap4 : ∀ i, 0 ≤ take091_4 w i ∧ take091_4 w i ≤ w i := by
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
  have mass4 : mass (take091_4 w) = mass w / 2 := by
    norm_num [mass, take091_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f1 w) + ((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f10 w))) + ((1 / 2 : ℝ) * (f13 w) + ((1 / 2 : ℝ) * (cut95 w) + (1 / 2 : ℝ) * (w 5)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have cap5 : ∀ i, 0 ≤ take091_5 w i ∧ take091_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take091_5 w) = mass w / 2 := by
    norm_num [mass, take091_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f1 w + f5 w) + (f14 w + (f15 w + 2 * (cut95 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95] ; ring
  have cap6 : ∀ i, 0 ≤ take091_6 w i ∧ take091_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take091_6 w) = mass w / 2 := by
    norm_num [mass, take091_6] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((33 / 1000 : ℝ) * (energy (take091_0 w)) + ((17 / 500 : ℝ) * (energy (take091_1 w)) + (4 / 125 : ℝ) * (energy (take091_2 w)))) + (((49 / 250 : ℝ) * (energy (take091_3 w)) + (61 / 500 : ℝ) * (energy (take091_4 w))) + ((67 / 500 : ℝ) * (energy (take091_5 w)) + (449 / 1000 : ℝ) * (energy (take091_6 w))))) := by
    calc
      0 ≤ ((((((((7 / 1000 : ℝ) * ((w 0) * (f7 w)) + (89 / 1000 : ℝ) * ((w 0) * (f13 w))) + ((159 / 1000 : ℝ) * ((w 0) * (cut95 w)) + (181 / 500 : ℝ) * ((w 1) * (cut95 w)))) + (((13 / 1000 : ℝ) * ((w 2) * (f8 w)) + (61 / 1000 : ℝ) * ((w 5) * (f2 w))) + ((67 / 500 : ℝ) * ((f1 w) * (f6 w)) + ((11 / 200 : ℝ) * ((f1 w) * (f8 w)) + (43 / 500 : ℝ) * ((f1 w) * (f13 w)))))) + ((((13 / 250 : ℝ) * ((f1 w) * (f19 w)) + (43 / 1000 : ℝ) * ((f1 w) * ((-(cut91 w))))) + ((29 / 125 : ℝ) * ((f1 w) * (cut92 w)) + (657 / 1000 : ℝ) * ((f1 w) * (cut95 w)))) + (((61 / 1000 : ℝ) * ((f2 w) * (f6 w)) + (31 / 200 : ℝ) * ((f2 w) * (f10 w))) + ((11 / 500 : ℝ) * ((f2 w) * (f13 w)) + ((191 / 500 : ℝ) * ((f2 w) * (f15 w)) + (61 / 1000 : ℝ) * ((f2 w) * (f18 w))))))) + (((((109 / 250 : ℝ) * ((f2 w) * (f19 w)) + (131 / 1000 : ℝ) * ((f2 w) * (cut92 w))) + ((399 / 1000 : ℝ) * ((f2 w) * (cut95 w)) + (38 / 125 : ℝ) * ((f5 w) * (f13 w)))) + (((1 / 4 : ℝ) * ((f5 w) * (f14 w)) + (92 / 125 : ℝ) * ((f5 w) * (f15 w))) + ((111 / 1000 : ℝ) * ((f5 w) * (f18 w)) + ((177 / 1000 : ℝ) * ((f5 w) * (f19 w)) + (49 / 200 : ℝ) * ((f5 w) * (f20 w)))))) + ((((13 / 125 : ℝ) * ((f5 w) * ((-(cut91 w)))) + (251 / 1000 : ℝ) * ((f5 w) * (cut92 w))) + ((189 / 500 : ℝ) * ((f5 w) * (cut94 w)) + ((893 / 1000 : ℝ) * ((f5 w) * (cut95 w)) + (121 / 1000 : ℝ) * ((f6 w) * (f7 w))))) + (((73 / 1000 : ℝ) * ((f6 w) * (f8 w)) + (21 / 200 : ℝ) * ((f7 w) * (f7 w))) + ((1 / 50 : ℝ) * ((f7 w) * (f10 w)) + ((119 / 500 : ℝ) * ((f7 w) * (f19 w)) + (13 / 1000 : ℝ) * ((f7 w) * ((-(cut89 w)))))))))) + ((((((83 / 500 : ℝ) * ((f7 w) * (cut92 w)) + (13 / 1000 : ℝ) * ((f7 w) * (cut94 w))) + ((3 / 125 : ℝ) * ((f7 w) * (cut95 w)) + (287 / 500 : ℝ) * ((f8 w) * (f19 w)))) + (((13 / 1000 : ℝ) * ((f8 w) * (cut88 w)) + (49 / 1000 : ℝ) * ((f8 w) * ((-(cut89 w))))) + ((381 / 1000 : ℝ) * ((f8 w) * (cut92 w)) + ((61 / 1000 : ℝ) * ((f8 w) * (cut94 w)) + (267 / 1000 : ℝ) * ((f8 w) * (cut95 w)))))) + ((((67 / 500 : ℝ) * ((f10 w) * (f10 w)) + (3 / 100 : ℝ) * ((f10 w) * (f14 w))) + ((3 / 250 : ℝ) * ((f10 w) * (f15 w)) + ((21 / 1000 : ℝ) * ((f10 w) * ((-(cut76 w)))) + (29 / 200 : ℝ) * ((f13 w) * (f13 w))))) + (((439 / 1000 : ℝ) * ((f15 w) * (cut84 w)) + (311 / 1000 : ℝ) * ((f19 w) * (f19 w))) + ((1 / 200 : ℝ) * ((f19 w) * (cut92 w)) + ((19 / 125 : ℝ) * ((f19 w) * (cut95 w)) + (24 / 125 : ℝ) * (((-(cut76 w))) * (cut92 w))))))) + (((((67 / 500 : ℝ) * (((-(cut89 w))) * (cut95 w)) + (141 / 1000 : ℝ) * ((cut92 w) * (cut95 w))) + ((67 / 500 : ℝ) * ((cut94 w) * (cut95 w)) + (27 / 1000 : ℝ) * ((cut95 w) * (cut95 w)))) + (((1203 / 64000 : ℝ) * (w 0 * w 0) + (187 / 32000 : ℝ) * (w 0 * w 1)) + ((22591 / 32000 : ℝ) * (w 0 * w 2) + ((191 / 32000 : ℝ) * (w 0 * w 3) + (179 / 32000 : ℝ) * (w 0 * w 4))))) + ((((31 / 6400 : ℝ) * (w 0 * w 5) + (159 / 32000 : ℝ) * (w 0 * w 6)) + ((159 / 32000 : ℝ) * (w 0 * w 7) + ((223 / 32000 : ℝ) * (w 0 * w 8) + (27 / 6400 : ℝ) * (w 0 * w 9)))) + (((167 / 32000 : ℝ) * (w 0 * w 10) + (159 / 32000 : ℝ) * (w 0 * w 11)) + ((203 / 32000 : ℝ) * (w 0 * w 12) + ((39 / 12800 : ℝ) * (w 1 * w 1) + (199 / 32000 : ℝ) * (w 1 * w 2)))))))) + (((((((199 / 32000 : ℝ) * (w 1 * w 3) + (31 / 6400 : ℝ) * (w 1 * w 4)) + ((163 / 32000 : ℝ) * (w 1 * w 5) + (167 / 32000 : ℝ) * (w 1 * w 6))) + (((167 / 32000 : ℝ) * (w 1 * w 7) + (199 / 32000 : ℝ) * (w 1 * w 8)) + ((143 / 32000 : ℝ) * (w 1 * w 9) + ((7 / 1280 : ℝ) * (w 1 * w 10) + (167 / 32000 : ℝ) * (w 1 * w 11))))) + ((((179 / 32000 : ℝ) * (w 1 * w 12) + (203 / 64000 : ℝ) * (w 2 * w 2)) + ((203 / 32000 : ℝ) * (w 2 * w 3) + ((159 / 32000 : ℝ) * (w 2 * w 4) + (167 / 32000 : ℝ) * (w 2 * w 5)))) + (((171 / 32000 : ℝ) * (w 2 * w 6) + (171 / 32000 : ℝ) * (w 2 * w 7)) + ((139 / 32000 : ℝ) * (w 2 * w 8) + ((179 / 32000 : ℝ) * (w 2 * w 9) + (179 / 32000 : ℝ) * (w 2 * w 10)))))) + (((((171 / 32000 : ℝ) * (w 2 * w 11) + (183 / 32000 : ℝ) * (w 2 * w 12)) + ((203 / 64000 : ℝ) * (w 3 * w 3) + (159 / 32000 : ℝ) * (w 3 * w 4))) + (((167 / 32000 : ℝ) * (w 3 * w 5) + (171 / 32000 : ℝ) * (w 3 * w 6)) + ((171 / 32000 : ℝ) * (w 3 * w 7) + ((139 / 32000 : ℝ) * (w 3 * w 8) + (179 / 32000 : ℝ) * (w 3 * w 9))))) + ((((179 / 32000 : ℝ) * (w 3 * w 10) + (171 / 32000 : ℝ) * (w 3 * w 11)) + ((183 / 32000 : ℝ) * (w 3 * w 12) + ((179 / 64000 : ℝ) * (w 4 * w 4) + (219 / 32000 : ℝ) * (w 4 * w 5)))) + (((223 / 32000 : ℝ) * (w 4 * w 6) + (191 / 32000 : ℝ) * (w 4 * w 7)) + ((191 / 32000 : ℝ) * (w 4 * w 8) + ((167 / 32000 : ℝ) * (w 4 * w 9) + (199 / 32000 : ℝ) * (w 4 * w 10))))))) + ((((((191 / 32000 : ℝ) * (w 4 * w 11) + (171 / 32000 : ℝ) * (w 4 * w 12)) + ((39 / 12800 : ℝ) * (w 5 * w 5) + (199 / 32000 : ℝ) * (w 5 * w 6))) + (((231 / 32000 : ℝ) * (w 5 * w 7) + (167 / 32000 : ℝ) * (w 5 * w 8)) + ((207 / 32000 : ℝ) * (w 5 * w 9) + ((7 / 1280 : ℝ) * (w 5 * w 10) + (199 / 32000 : ℝ) * (w 5 * w 11))))) + ((((8723 / 32000 : ℝ) * (w 5 * w 12) + (203 / 64000 : ℝ) * (w 6 * w 6)) + ((203 / 32000 : ℝ) * (w 6 * w 7) + ((171 / 32000 : ℝ) * (w 6 * w 8) + (211 / 32000 : ℝ) * (w 6 * w 9)))) + (((179 / 32000 : ℝ) * (w 6 * w 10) + (203 / 32000 : ℝ) * (w 6 * w 11)) + ((151 / 32000 : ℝ) * (w 6 * w 12) + ((203 / 64000 : ℝ) * (w 7 * w 7) + (171 / 32000 : ℝ) * (w 7 * w 8)))))) + (((((179 / 32000 : ℝ) * (w 7 * w 9) + (211 / 32000 : ℝ) * (w 7 * w 10)) + ((171 / 32000 : ℝ) * (w 7 * w 11) + (183 / 32000 : ℝ) * (w 7 * w 12))) + (((203 / 64000 : ℝ) * (w 8 * w 8) + (179 / 32000 : ℝ) * (w 8 * w 9)) + ((179 / 32000 : ℝ) * (w 8 * w 10) + ((203 / 32000 : ℝ) * (w 8 * w 11) + (183 / 32000 : ℝ) * (w 8 * w 12))))) + ((((31 / 12800 : ℝ) * (w 9 * w 9) + (219 / 32000 : ℝ) * (w 9 * w 10)) + ((147 / 32000 : ℝ) * (w 9 * w 11) + ((223 / 32000 : ℝ) * (w 9 * w 12) + (31 / 12800 : ℝ) * (w 10 * w 10)))) + (((211 / 32000 : ℝ) * (w 10 * w 11) + (159 / 32000 : ℝ) * (w 10 * w 12)) + ((139 / 64000 : ℝ) * (w 11 * w 11) + ((247 / 32000 : ℝ) * (w 11 * w 12) + (163 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h20)) (mul_nonneg (by norm_num) (mul_nonneg h0 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h45)) (mul_nonneg (by norm_num) (mul_nonneg h1 h45)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h21)) (mul_nonneg (by norm_num) (mul_nonneg h5 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h21)) (mul_nonneg (by norm_num) (mul_nonneg h14 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (mul_nonneg (by norm_num) (mul_nonneg h14 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h42)) (mul_nonneg (by norm_num) (mul_nonneg h14 h45)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h45)) (mul_nonneg (by norm_num) (mul_nonneg h18 h26)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h27)) (mul_nonneg (by norm_num) (mul_nonneg h18 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h41)) (mul_nonneg (by norm_num) (mul_nonneg h18 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h45)) (mul_nonneg (by norm_num) (mul_nonneg h19 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h20 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h42)) (mul_nonneg (by norm_num) (mul_nonneg h20 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h45)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (mul_nonneg (by norm_num) (mul_nonneg h21 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h44)) (mul_nonneg (by norm_num) (mul_nonneg h21 h45)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h26 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h45)) (mul_nonneg (by norm_num) (mul_nonneg h36 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h45)) (mul_nonneg (by norm_num) (mul_nonneg h42 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h44 h45)) (mul_nonneg (by norm_num) (mul_nonneg h45 h45)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, take091_0, take091_1, take091_2, take091_3, take091_4, take091_5, take091_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take091_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take091_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take091_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take091_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take091_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take091_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take091_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell091
end E128Session82f0.QFull
