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

def take094_0 (w : W) : W := fun i => match i.val with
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

def take094_1 (w : W) : W := fun i => match i.val with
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

def take094_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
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

def take094_3 (w : W) : W := fun i => match i.val with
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

def take094_4 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take094_5 (w : W) : W := fun i => match i.val with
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

def take094_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take094_7 (w : W) : W := fun i => match i.val with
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

def take094_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take094_9 (w : W) : W := fun i => match i.val with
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

def take094_10 (w : W) : W := fun i => match i.val with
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

theorem cell094 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ cut92 w)
    (h43 : 0 ≤ (-(cut93 w)))
    (h44 : 0 ≤ cut94 w)
    (_h45 : 0 ≤ (-(cut95 w)))
    (h46 : 0 ≤ (-(cut96 w)))
    (h47 : 0 ≤ (-(cut97 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut96 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap0 : ∀ i, 0 ≤ take094_0 w i ∧ take094_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take094_0 w) = mass w / 2 := by
    norm_num [mass, take094_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut94 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi1 : 0 ≤ w 10 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap1 : ∀ i, 0 ≤ take094_1 w i ∧ take094_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take094_1 w) = mass w / 2 := by
    norm_num [mass, take094_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi2 : 0 ≤ w 1 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f16 w))) + ((1 / 2 : ℝ) * (cut84 w) + ((1 / 2 : ℝ) * ((-(cut85 w))) + (1 / 2 : ℝ) * ((-(cut97 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap2 : ∀ i, 0 ≤ take094_2 w i ∧ take094_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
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
  have mass2 : mass (take094_2 w) = mass w / 2 := by
    norm_num [mass, take094_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap3 : ∀ i, 0 ≤ take094_3 w i ∧ take094_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take094_3 w) = mass w / 2 := by
    norm_num [mass, take094_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut95 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap4 : ∀ i, 0 ≤ take094_4 w i ∧ take094_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take094_4 w) = mass w / 2 := by
    norm_num [mass, take094_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap5 : ∀ i, 0 ≤ take094_5 w i ∧ take094_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take094_5 w) = mass w / 2 := by
    norm_num [mass, take094_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut93 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap6 : ∀ i, 0 ≤ take094_6 w i ∧ take094_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take094_6 w) = mass w / 2 := by
    norm_num [mass, take094_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap7 : ∀ i, 0 ≤ take094_7 w i ∧ take094_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take094_7 w) = mass w / 2 := by
    norm_num [mass, take094_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi8 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap8 : ∀ i, 0 ≤ take094_8 w i ∧ take094_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take094_8 w) = mass w / 2 := by
    norm_num [mass, take094_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi9 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap9 : ∀ i, 0 ≤ take094_9 w i ∧ take094_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take094_9 w) = mass w / 2 := by
    norm_num [mass, take094_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((-(cut97 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi10 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap10 : ∀ i, 0 ≤ take094_10 w i ∧ take094_10 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take094_10 w) = mass w / 2 := by
    norm_num [mass, take094_10] ; ring
  have square0 : 0 ≤ (809 / 2000000 : ℝ) * (((((8 * (w 0) + 2 * (w 1)) + ((-2) * (w 2) + (6 * (w 4) + 4 * (w 6)))) + (((-7) * (w 7) + ((-6) * (w 8) + 3 * (w 9))) + ((-4) * (w 10) + ((-7) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (10901 / 5000000 : ℝ) * (((((8 * (w 0) + (w 1 + 3 * (w 2))) + ((-5) * (w 3) + ((-(w 4)) + (-4) * (w 5)))) + ((w 6 + ((-(w 7)) + (-(w 8)))) + (4 * (w 9) + ((-(w 10)) + (-(w 11))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (333 / 1250000 : ℝ) * (((((w 0 + ((-(w 1)) + 6 * (w 2))) + ((-2) * (w 3) + ((-4) * (w 4) + (-5) * (w 5)))) + ((2 * (w 6) + (3 * (w 7) + (-4) * (w 9))) + ((-(w 10)) + (2 * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (793 / 2500000 : ℝ) * (((((3 * (w 0) + 4 * (w 1)) + ((-(w 3)) + ((-(w 4)) + (-2) * (w 6)))) + (((-2) * (w 8) + w 9) + ((-4) * (w 10) + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (199 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + (-7) * (w 2))) + ((-2) * (w 3) + (w 4 + 3 * (w 5)))) + (((-(w 6)) + (4 * (w 7) + 6 * (w 8))) + ((8 * (w 9) + 2 * (w 10)) + ((-4) * (w 11) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (3183 / 10000000 : ℝ) * (((((2 * (w 0) + (7 * (w 1) + (-3) * (w 2))) + (6 * (w 3) + (3 * (w 5) + (-3) * (w 6)))) + (((-5) * (w 7) + ((-4) * (w 8) + (-2) * (w 9))) + ((-8) * (w 10) + ((-2) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (473 / 1250000 : ℝ) * (((((w 0 + (4 * (w 1) + (-2) * (w 2))) + (3 * (w 3) + (2 * (w 5) + (-2) * (w 6)))) + (((-3) * (w 7) + ((-2) * (w 8) + (-(w 9)))) + ((-4) * (w 10) + ((-(w 11)) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (13573 / 10000000 : ℝ) * (((((6 * (w 2) + w 3) + ((-3) * (w 4) + ((-3) * (w 5) + w 6))) + (((-(w 7)) + (w 8 + (-6) * (w 9))) + (w 10 + ((-2) * (w 11) + 5 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (421 / 500000 : ℝ) * (((((4 * (w 0) + 6 * (w 1)) + ((-3) * (w 2) + ((-(w 3)) + w 4))) + ((2 * (w 5) + ((-4) * (w 7) + (-3) * (w 8))) + ((-3) * (w 10) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (1963 / 625000 : ℝ) * (((((3 * (w 0) + 4 * (w 1)) + ((-2) * (w 2) + ((-(w 3)) + w 5))) + (((-2) * (w 7) + (-2) * (w 8)) + ((-2) * (w 10) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (5377 / 10000000 : ℝ) * (((((8 * (w 0) + 3 * (w 1)) + ((-(w 2)) + ((-4) * (w 3) + (-4) * (w 4)))) + (((-5) * (w 6) + (4 * (w 7) + (-2) * (w 8))) + (5 * (w 9) + (2 * (w 10) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (22707 / 10000000 : ℝ) * (((((3 * (w 0) + (2 * (w 1) + w 2)) + ((-(w 4)) + ((-2) * (w 5) + w 6))) + (((-2) * (w 7) + (w 8 + (-2) * (w 9))) + ((-4) * (w 10) + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (9383 / 10000000 : ℝ) * (((((6 * (w 0) + 5 * (w 1)) + (2 * (w 2) + ((-5) * (w 4) + (-(w 5))))) + (((-4) * (w 6) + ((-2) * (w 7) + (-4) * (w 8))) + ((-(w 9)) + ((-(w 11)) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (187 / 10000000 : ℝ) * (((((8 * (w 0) + (7 * (w 1) + 3 * (w 2))) + (w 3 + ((-6) * (w 4) + (-(w 5))))) + (((-5) * (w 6) + ((-2) * (w 7) + (-5) * (w 8))) + ((-2) * (w 9) + ((-(w 11)) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square14 : 0 ≤ (24 / 15625 : ℝ) * (((((w 0 + 3 * (w 2)) + ((-(w 3)) + ((-3) * (w 4) + (-(w 5))))) + (((-(w 6)) + (2 * (w 7) + (-(w 8)))) + (w 10 + (2 * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square15 : 0 ≤ (5011 / 10000000 : ℝ) * (((((8 * (w 0) + (2 * (w 1) + (-4) * (w 2))) + ((-5) * (w 3) + ((-2) * (w 4) + (-3) * (w 5)))) + (((-(w 6)) + ((-(w 7)) + 2 * (w 8))) + ((7 * (w 9) + (-5) * (w 10)) + ((-(w 11)) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square16 : 0 ≤ (6723 / 2500000 : ℝ) * (((((2 * (w 0) + (3 * (w 1) + 2 * (w 2))) + (2 * (w 3) + ((-(w 4)) + (-(w 6))))) + (((-2) * (w 7) + ((-(w 8)) + (-3) * (w 9))) + ((-(w 10)) + ((-3) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((215279 / 2500000 : ℝ) * (energy (take094_0 w)) + (569877 / 10000000 : ℝ) * (energy (take094_1 w))) + ((9407 / 312500 : ℝ) * (energy (take094_2 w)) + ((25013 / 10000000 : ℝ) * (energy (take094_3 w)) + (35979 / 1250000 : ℝ) * (energy (take094_4 w))))) + (((52039 / 156250 : ℝ) * (energy (take094_5 w)) + ((105149 / 5000000 : ℝ) * (energy (take094_6 w)) + (1944399 / 10000000 : ℝ) * (energy (take094_7 w)))) + ((77617 / 2500000 : ℝ) * (energy (take094_8 w)) + ((320151 / 2000000 : ℝ) * (energy (take094_9 w)) + (279361 / 5000000 : ℝ) * (energy (take094_10 w)))))) := by
    calc
      0 ≤ ((((((((153753 / 10000000 : ℝ) * ((w 2) * (f7 w)) + (36351 / 500000 : ℝ) * ((w 2) * (f9 w))) + ((60271 / 5000000 : ℝ) * ((w 2) * (f16 w)) + ((645959 / 10000000 : ℝ) * ((w 2) * (f19 w)) + (19021 / 400000 : ℝ) * ((w 2) * ((-(cut0 w))))))) + (((127391 / 500000 : ℝ) * ((w 2) * (cut88 w)) + (71923 / 10000000 : ℝ) * ((w 2) * ((-(cut97 w))))) + ((726017 / 5000000 : ℝ) * ((w 5) * (f7 w)) + ((130323 / 10000000 : ℝ) * ((w 5) * ((-(cut45 w)))) + (10703 / 625000 : ℝ) * ((w 5) * ((-(cut76 w)))))))) + ((((1099033 / 5000000 : ℝ) * ((w 5) * ((-(cut85 w)))) + (971661 / 10000000 : ℝ) * ((w 5) * ((-(cut93 w))))) + ((1103033 / 10000000 : ℝ) * ((w 5) * ((-(cut97 w)))) + ((412681 / 5000000 : ℝ) * ((f1 w) * (f2 w)) + (2159273 / 10000000 : ℝ) * ((f1 w) * (f20 w))))) + (((25787 / 2000000 : ℝ) * ((f1 w) * ((-(cut45 w)))) + ((8879 / 156250 : ℝ) * ((f1 w) * ((-(cut91 w)))) + (207163 / 10000000 : ℝ) * ((f1 w) * (cut94 w)))) + ((758809 / 10000000 : ℝ) * ((f2 w) * (f2 w)) + ((1164321 / 10000000 : ℝ) * ((f2 w) * (f3 w)) + (46653 / 156250 : ℝ) * ((f2 w) * (f5 w))))))) + (((((40233 / 312500 : ℝ) * ((f2 w) * (f10 w)) + (51189 / 2500000 : ℝ) * ((f2 w) * (f17 w))) + ((379 / 80000 : ℝ) * ((f2 w) * (f18 w)) + ((325143 / 5000000 : ℝ) * ((f2 w) * (f20 w)) + (44889 / 10000000 : ℝ) * ((f2 w) * ((-(cut0 w))))))) + (((4317 / 50000 : ℝ) * ((f2 w) * ((-(cut93 w)))) + (93173 / 400000 : ℝ) * ((f4 w) * (f19 w))) + ((941443 / 10000000 : ℝ) * ((f5 w) * (f10 w)) + ((103453 / 5000000 : ℝ) * ((f5 w) * (f16 w)) + (162681 / 10000000 : ℝ) * ((f5 w) * (f19 w)))))) + ((((2214671 / 10000000 : ℝ) * ((f5 w) * (f20 w)) + (42541 / 400000 : ℝ) * ((f5 w) * (cut84 w))) + ((570633 / 2500000 : ℝ) * ((f5 w) * ((-(cut97 w)))) + ((523871 / 5000000 : ℝ) * ((f6 w) * (f16 w)) + (87789 / 10000000 : ℝ) * ((f6 w) * ((-(cut91 w))))))) + (((490797 / 10000000 : ℝ) * ((f7 w) * (f10 w)) + ((279699 / 2000000 : ℝ) * ((f7 w) * (cut84 w)) + (722443 / 10000000 : ℝ) * ((f7 w) * (cut92 w)))) + ((77403 / 5000000 : ℝ) * ((f8 w) * (f13 w)) + ((2238217 / 10000000 : ℝ) * ((f8 w) * (f19 w)) + (44389 / 1250000 : ℝ) * ((f8 w) * (f20 w)))))))) + ((((((203309 / 2500000 : ℝ) * ((f8 w) * (cut88 w)) + (867549 / 2500000 : ℝ) * ((f8 w) * (cut94 w))) + ((7237 / 10000000 : ℝ) * ((f9 w) * (f20 w)) + ((170739 / 5000000 : ℝ) * ((f9 w) * (cut94 w)) + (291107 / 5000000 : ℝ) * ((f10 w) * (f10 w))))) + (((128301 / 1000000 : ℝ) * ((f10 w) * (f14 w)) + (501783 / 10000000 : ℝ) * ((f10 w) * (cut94 w))) + ((211827 / 10000000 : ℝ) * ((f13 w) * ((-(cut85 w)))) + ((41259 / 2500000 : ℝ) * ((f14 w) * (cut84 w)) + (47239 / 1250000 : ℝ) * ((f17 w) * (cut94 w)))))) + ((((300147 / 2000000 : ℝ) * ((f19 w) * ((-(cut85 w)))) + (10179 / 2500000 : ℝ) * ((f19 w) * ((-(cut89 w))))) + ((217127 / 10000000 : ℝ) * ((f19 w) * (cut94 w)) + ((104557 / 10000000 : ℝ) * ((f20 w) * ((-(cut85 w)))) + (439057 / 10000000 : ℝ) * ((f20 w) * ((-(cut93 w))))))) + (((1432039 / 10000000 : ℝ) * ((f20 w) * ((-(cut96 w)))) + ((438959 / 10000000 : ℝ) * (((-(cut0 w))) * (cut92 w)) + (421751 / 5000000 : ℝ) * (((-(cut0 w))) * (cut94 w)))) + ((70307 / 10000000 : ℝ) * ((cut84 w) * ((-(cut85 w)))) + ((1459223 / 10000000 : ℝ) * (((-(cut89 w))) * (cut94 w)) + (809 / 2000000 : ℝ) * (((((8 * (w 0) + 2 * (w 1)) + ((-2) * (w 2) + (6 * (w 4) + 4 * (w 6)))) + (((-7) * (w 7) + ((-6) * (w 8) + 3 * (w 9))) + ((-4) * (w 10) + ((-7) * (w 11) + 6 * (w 12)))))) ^ 2)))))) + (((((10901 / 5000000 : ℝ) * (((((8 * (w 0) + (w 1 + 3 * (w 2))) + ((-5) * (w 3) + ((-(w 4)) + (-4) * (w 5)))) + ((w 6 + ((-(w 7)) + (-(w 8)))) + (4 * (w 9) + ((-(w 10)) + (-(w 11))))))) ^ 2) + (333 / 1250000 : ℝ) * (((((w 0 + ((-(w 1)) + 6 * (w 2))) + ((-2) * (w 3) + ((-4) * (w 4) + (-5) * (w 5)))) + ((2 * (w 6) + (3 * (w 7) + (-4) * (w 9))) + ((-(w 10)) + (2 * (w 11) + w 12))))) ^ 2)) + ((793 / 2500000 : ℝ) * (((((3 * (w 0) + 4 * (w 1)) + ((-(w 3)) + ((-(w 4)) + (-2) * (w 6)))) + (((-2) * (w 8) + w 9) + ((-4) * (w 10) + ((-(w 11)) + w 12))))) ^ 2) + ((199 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + (-7) * (w 2))) + ((-2) * (w 3) + (w 4 + 3 * (w 5)))) + (((-(w 6)) + (4 * (w 7) + 6 * (w 8))) + ((8 * (w 9) + 2 * (w 10)) + ((-4) * (w 11) + (-4) * (w 12)))))) ^ 2) + (3183 / 10000000 : ℝ) * (((((2 * (w 0) + (7 * (w 1) + (-3) * (w 2))) + (6 * (w 3) + (3 * (w 5) + (-3) * (w 6)))) + (((-5) * (w 7) + ((-4) * (w 8) + (-2) * (w 9))) + ((-8) * (w 10) + ((-2) * (w 11) + 4 * (w 12)))))) ^ 2)))) + (((473 / 1250000 : ℝ) * (((((w 0 + (4 * (w 1) + (-2) * (w 2))) + (3 * (w 3) + (2 * (w 5) + (-2) * (w 6)))) + (((-3) * (w 7) + ((-2) * (w 8) + (-(w 9)))) + ((-4) * (w 10) + ((-(w 11)) + 2 * (w 12)))))) ^ 2) + ((13573 / 10000000 : ℝ) * (((((6 * (w 2) + w 3) + ((-3) * (w 4) + ((-3) * (w 5) + w 6))) + (((-(w 7)) + (w 8 + (-6) * (w 9))) + (w 10 + ((-2) * (w 11) + 5 * (w 12)))))) ^ 2) + (421 / 500000 : ℝ) * (((((4 * (w 0) + 6 * (w 1)) + ((-3) * (w 2) + ((-(w 3)) + w 4))) + ((2 * (w 5) + ((-4) * (w 7) + (-3) * (w 8))) + ((-3) * (w 10) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2))) + ((1963 / 625000 : ℝ) * (((((3 * (w 0) + 4 * (w 1)) + ((-2) * (w 2) + ((-(w 3)) + w 5))) + (((-2) * (w 7) + (-2) * (w 8)) + ((-2) * (w 10) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) + ((5377 / 10000000 : ℝ) * (((((8 * (w 0) + 3 * (w 1)) + ((-(w 2)) + ((-4) * (w 3) + (-4) * (w 4)))) + (((-5) * (w 6) + (4 * (w 7) + (-2) * (w 8))) + (5 * (w 9) + (2 * (w 10) + (-3) * (w 12)))))) ^ 2) + (22707 / 10000000 : ℝ) * (((((3 * (w 0) + (2 * (w 1) + w 2)) + ((-(w 4)) + ((-2) * (w 5) + w 6))) + (((-2) * (w 7) + (w 8 + (-2) * (w 9))) + ((-4) * (w 10) + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2))))) + ((((9383 / 10000000 : ℝ) * (((((6 * (w 0) + 5 * (w 1)) + (2 * (w 2) + ((-5) * (w 4) + (-(w 5))))) + (((-4) * (w 6) + ((-2) * (w 7) + (-4) * (w 8))) + ((-(w 9)) + ((-(w 11)) + 4 * (w 12)))))) ^ 2) + (187 / 10000000 : ℝ) * (((((8 * (w 0) + (7 * (w 1) + 3 * (w 2))) + (w 3 + ((-6) * (w 4) + (-(w 5))))) + (((-5) * (w 6) + ((-2) * (w 7) + (-5) * (w 8))) + ((-2) * (w 9) + ((-(w 11)) + 6 * (w 12)))))) ^ 2)) + ((24 / 15625 : ℝ) * (((((w 0 + 3 * (w 2)) + ((-(w 3)) + ((-3) * (w 4) + (-(w 5))))) + (((-(w 6)) + (2 * (w 7) + (-(w 8)))) + (w 10 + (2 * (w 11) + (-(w 12))))))) ^ 2) + ((5011 / 10000000 : ℝ) * (((((8 * (w 0) + (2 * (w 1) + (-4) * (w 2))) + ((-5) * (w 3) + ((-2) * (w 4) + (-3) * (w 5)))) + (((-(w 6)) + ((-(w 7)) + 2 * (w 8))) + ((7 * (w 9) + (-5) * (w 10)) + ((-(w 11)) + (-(w 12))))))) ^ 2) + (6723 / 2500000 : ℝ) * (((((2 * (w 0) + (3 * (w 1) + 2 * (w 2))) + (2 * (w 3) + ((-(w 4)) + (-(w 6))))) + (((-2) * (w 7) + ((-(w 8)) + (-3) * (w 9))) + ((-(w 10)) + ((-3) * (w 11) + 4 * (w 12)))))) ^ 2)))) + (((3717 / 160000000 : ℝ) * (w 0 * w 0) + ((1709 / 40000000 : ℝ) * (w 0 * w 1) + (2421 / 80000000 : ℝ) * (w 0 * w 2))) + ((289 / 8000000 : ℝ) * (w 0 * w 3) + ((3229 / 80000000 : ℝ) * (w 0 * w 4) + (1641 / 40000000 : ℝ) * (w 0 * w 5)))))))) + (((((((2947 / 80000000 : ℝ) * (w 0 * w 6) + (2913 / 80000000 : ℝ) * (w 0 * w 7)) + ((721 / 20000000 : ℝ) * (w 0 * w 8) + ((1807 / 40000000 : ℝ) * (w 0 * w 9) + (2793 / 80000000 : ℝ) * (w 0 * w 10)))) + (((1361 / 40000000 : ℝ) * (w 0 * w 11) + (3081 / 80000000 : ℝ) * (w 0 * w 12)) + ((3359 / 160000000 : ℝ) * (w 1 * w 1) + ((1357 / 40000000 : ℝ) * (w 1 * w 2) + (603 / 16000000 : ℝ) * (w 1 * w 3))))) + ((((1589 / 40000000 : ℝ) * (w 1 * w 4) + (3239 / 80000000 : ℝ) * (w 1 * w 5)) + ((381 / 10000000 : ℝ) * (w 1 * w 6) + ((1459 / 40000000 : ℝ) * (w 1 * w 7) + (2977 / 80000000 : ℝ) * (w 1 * w 8)))) + (((3299 / 80000000 : ℝ) * (w 1 * w 9) + ((283 / 8000000 : ℝ) * (w 1 * w 10) + (563 / 16000000 : ℝ) * (w 1 * w 11))) + ((1567 / 40000000 : ℝ) * (w 1 * w 12) + ((3109 / 160000000 : ℝ) * (w 2 * w 2) + (127773 / 8000000 : ℝ) * (w 2 * w 3)))))) + (((((3213 / 80000000 : ℝ) * (w 2 * w 4) + (329 / 8000000 : ℝ) * (w 2 * w 5)) + ((623 / 16000000 : ℝ) * (w 2 * w 6) + ((3193 / 80000000 : ℝ) * (w 2 * w 7) + (853 / 20000000 : ℝ) * (w 2 * w 8)))) + (((1411 / 40000000 : ℝ) * (w 2 * w 9) + (3473 / 80000000 : ℝ) * (w 2 * w 10)) + ((301 / 8000000 : ℝ) * (w 2 * w 11) + ((3073 / 80000000 : ℝ) * (w 2 * w 12) + (3263 / 160000000 : ℝ) * (w 3 * w 3))))) + ((((1581 / 40000000 : ℝ) * (w 3 * w 4) + (3007 / 80000000 : ℝ) * (w 3 * w 5)) + ((409 / 10000000 : ℝ) * (w 3 * w 6) + ((1483 / 40000000 : ℝ) * (w 3 * w 7) + (3049 / 80000000 : ℝ) * (w 3 * w 8)))) + (((2771 / 80000000 : ℝ) * (w 3 * w 9) + ((1511 / 40000000 : ℝ) * (w 3 * w 10) + (3047 / 80000000 : ℝ) * (w 3 * w 11))) + ((1639 / 40000000 : ℝ) * (w 3 * w 12) + ((3237 / 160000000 : ℝ) * (w 4 * w 4) + (301 / 8000000 : ℝ) * (w 4 * w 5))))))) + ((((((3307 / 80000000 : ℝ) * (w 4 * w 6) + (2833 / 80000000 : ℝ) * (w 4 * w 7)) + ((699 / 20000000 : ℝ) * (w 4 * w 8) + ((1479 / 40000000 : ℝ) * (w 4 * w 9) + (2881 / 80000000 : ℝ) * (w 4 * w 10)))) + (((1497 / 40000000 : ℝ) * (w 4 * w 11) + (3377 / 80000000 : ℝ) * (w 4 * w 12)) + ((2959 / 160000000 : ℝ) * (w 5 * w 5) + ((393 / 10000000 : ℝ) * (w 5 * w 6) + (1527 / 40000000 : ℝ) * (w 5 * w 7))))) + ((((2881 / 80000000 : ℝ) * (w 5 * w 8) + (2987 / 80000000 : ℝ) * (w 5 * w 9)) + ((1479 / 40000000 : ℝ) * (w 5 * w 10) + ((3159 / 80000000 : ℝ) * (w 5 * w 11) + (1571 / 40000000 : ℝ) * (w 5 * w 12)))) + (((3281 / 160000000 : ℝ) * (w 6 * w 6) + ((2807 / 80000000 : ℝ) * (w 6 * w 7) + (1513 / 40000000 : ℝ) * (w 6 * w 8))) + ((729 / 20000000 : ℝ) * (w 6 * w 9) + ((611 / 16000000 : ℝ) * (w 6 * w 10) + (73 / 2000000 : ℝ) * (w 6 * w 11)))))) + (((((3367 / 80000000 : ℝ) * (w 6 * w 12) + (3517 / 160000000 : ℝ) * (w 7 * w 7)) + ((407 / 10000000 : ℝ) * (w 7 * w 8) + ((1601 / 40000000 : ℝ) * (w 7 * w 9) + (3461 / 80000000 : ℝ) * (w 7 * w 10)))) + (((1723 / 40000000 : ℝ) * (w 7 * w 11) + ((2661 / 80000000 : ℝ) * (w 7 * w 12) + (3251 / 160000000 : ℝ) * (w 8 * w 8))) + ((2869 / 80000000 : ℝ) * (w 8 * w 9) + ((403 / 10000000 : ℝ) * (w 8 * w 10) + (3393 / 80000000 : ℝ) * (w 8 * w 11))))) + ((((377 / 10000000 : ℝ) * (w 8 * w 12) + (3511 / 160000000 : ℝ) * (w 9 * w 9)) + ((1441 / 40000000 : ℝ) * (w 9 * w 10) + ((3227 / 80000000 : ℝ) * (w 9 * w 11) + (1441 / 40000000 : ℝ) * (w 9 * w 12)))) + (((3469 / 160000000 : ℝ) * (w 10 * w 10) + ((1679 / 40000000 : ℝ) * (w 10 * w 11) + (577 / 16000000 : ℝ) * (w 10 * w 12))) + ((3359 / 160000000 : ℝ) * (w 11 * w 11) + ((1339 / 40000000 : ℝ) * (w 11 * w 12) + (3501 / 160000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h20)) (mul_nonneg (by norm_num) (mul_nonneg h2 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h32)) (mul_nonneg (by norm_num) (mul_nonneg h2 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h39)) (mul_nonneg (by norm_num) (mul_nonneg h2 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (mul_nonneg (by norm_num) (mul_nonneg h5 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h38)) (mul_nonneg (by norm_num) (mul_nonneg h5 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h41)) (mul_nonneg (by norm_num) (mul_nonneg h14 h44)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h29)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (mul_nonneg (by norm_num) (mul_nonneg h19 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h37)) (mul_nonneg (by norm_num) (mul_nonneg h20 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (mul_nonneg (by norm_num) (mul_nonneg h21 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h44)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (mul_nonneg (by norm_num) (mul_nonneg h30 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h32 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (mul_nonneg (by norm_num) (mul_nonneg h33 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h42)) (mul_nonneg (by norm_num) (mul_nonneg h34 h44)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h44)) square0))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg square1 square2) (add_nonneg square3 (add_nonneg square4 square5))) (add_nonneg (add_nonneg square6 (add_nonneg square7 square8)) (add_nonneg square9 (add_nonneg square10 square11)))) (add_nonneg (add_nonneg (add_nonneg square12 square13) (add_nonneg square14 (add_nonneg square15 square16))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97, take094_0, take094_1, take094_2, take094_3, take094_4, take094_5, take094_6, take094_7, take094_8, take094_9, take094_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take094_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take094_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take094_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take094_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take094_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take094_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take094_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take094_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take094_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take094_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take094_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell094
end E128Session82f0.QFull
