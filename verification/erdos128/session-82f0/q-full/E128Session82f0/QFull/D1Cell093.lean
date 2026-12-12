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

def take093_0 (w : W) : W := fun i => match i.val with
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

def take093_1 (w : W) : W := fun i => match i.val with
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

def take093_2 (w : W) : W := fun i => match i.val with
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

def take093_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take093_4 (w : W) : W := fun i => match i.val with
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

def take093_5 (w : W) : W := fun i => match i.val with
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

def take093_6 (w : W) : W := fun i => match i.val with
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

def take093_7 (w : W) : W := fun i => match i.val with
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

def take093_8 (w : W) : W := fun i => match i.val with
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

def take093_9 (w : W) : W := fun i => match i.val with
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

def take093_10 (w : W) : W := fun i => match i.val with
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

def take093_11 (w : W) : W := fun i => match i.val with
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

theorem cell093 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (_h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (_h42 : 0 ≤ cut92 w)
    (h43 : 0 ≤ (-(cut93 w)))
    (h44 : 0 ≤ cut94 w)
    (_h45 : 0 ≤ (-(cut95 w)))
    (_h46 : 0 ≤ (-(cut96 w)))
    (h47 : 0 ≤ cut97 w) : Good w := by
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
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap0 : ∀ i, 0 ≤ take093_0 w i ∧ take093_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take093_0 w) = mass w / 2 := by
    norm_num [mass, take093_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut96 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap1 : ∀ i, 0 ≤ take093_1 w i ∧ take093_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take093_1 w) = mass w / 2 := by
    norm_num [mass, take093_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f6 w) + ((1 / 2 : ℝ) * (f7 w) + (1 / 2 : ℝ) * (f8 w))) + (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * ((-(cut0 w)))) + ((1 / 2 : ℝ) * (cut84 w) + (1 / 2 : ℝ) * ((-(cut85 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut97 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap2 : ∀ i, 0 ≤ take093_2 w i ∧ take093_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take093_2 w) = mass w / 2 := by
    norm_num [mass, take093_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap3 : ∀ i, 0 ≤ take093_3 w i ∧ take093_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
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
  have mass3 : mass (take093_3 w) = mass w / 2 := by
    norm_num [mass, take093_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut94 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi4 : 0 ≤ w 10 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap4 : ∀ i, 0 ≤ take093_4 w i ∧ take093_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take093_4 w) = mass w / 2 := by
    norm_num [mass, take093_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap5 : ∀ i, 0 ≤ take093_5 w i ∧ take093_5 w i ≤ w i := by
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
  have mass5 : mass (take093_5 w) = mass w / 2 := by
    norm_num [mass, take093_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi6 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut94 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap6 : ∀ i, 0 ≤ take093_6 w i ∧ take093_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take093_6 w) = mass w / 2 := by
    norm_num [mass, take093_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut95 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap7 : ∀ i, 0 ≤ take093_7 w i ∧ take093_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take093_7 w) = mass w / 2 := by
    norm_num [mass, take093_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi8 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap8 : ∀ i, 0 ≤ take093_8 w i ∧ take093_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take093_8 w) = mass w / 2 := by
    norm_num [mass, take093_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut93 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi9 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap9 : ∀ i, 0 ≤ take093_9 w i ∧ take093_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take093_9 w) = mass w / 2 := by
    norm_num [mass, take093_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi10 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap10 : ∀ i, 0 ≤ take093_10 w i ∧ take093_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take093_10 w) = mass w / 2 := by
    norm_num [mass, take093_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have hi11 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97] ; ring
  have cap11 : ∀ i, 0 ≤ take093_11 w i ∧ take093_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take093_11 w) = mass w / 2 := by
    norm_num [mass, take093_11] ; ring
  have square0 : 0 ≤ (43 / 100000 : ℝ) * (((((7 * (w 0) + (-4) * (w 1)) + (8 * (w 2) + ((-7) * (w 3) + 2 * (w 4)))) + (((-6) * (w 5) + (8 * (w 6) + w 7)) + ((-5) * (w 8) + ((-(w 9)) + 5 * (w 10)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((1109 / 20000 : ℝ) * (energy (take093_0 w)) + ((2883 / 20000 : ℝ) * (energy (take093_1 w)) + (7959 / 50000 : ℝ) * (energy (take093_2 w)))) + ((2523 / 100000 : ℝ) * (energy (take093_3 w)) + ((1079 / 25000 : ℝ) * (energy (take093_4 w)) + (1913 / 100000 : ℝ) * (energy (take093_5 w))))) + (((103 / 6250 : ℝ) * (energy (take093_6 w)) + ((2713 / 25000 : ℝ) * (energy (take093_7 w)) + (517 / 2500 : ℝ) * (energy (take093_8 w)))) + ((2467 / 100000 : ℝ) * (energy (take093_9 w)) + ((15089 / 100000 : ℝ) * (energy (take093_10 w)) + (2317 / 50000 : ℝ) * (energy (take093_11 w)))))) := by
    calc
      0 ≤ ((((((((73 / 1000 : ℝ) * ((w 0) * (f7 w)) + (3703 / 100000 : ℝ) * ((w 2) * (f10 w))) + ((1463 / 20000 : ℝ) * ((w 2) * (f19 w)) + ((2849 / 100000 : ℝ) * ((w 2) * ((-(cut0 w)))) + (1981 / 100000 : ℝ) * ((w 2) * ((-(cut45 w))))))) + (((1233 / 10000 : ℝ) * ((w 2) * (cut88 w)) + (4879 / 100000 : ℝ) * ((w 2) * (cut94 w))) + ((3223 / 100000 : ℝ) * ((w 5) * (f19 w)) + ((1241 / 6250 : ℝ) * ((w 6) * (cut97 w)) + (6269 / 100000 : ℝ) * ((f0 w) * (f20 w)))))) + ((((127 / 2000 : ℝ) * ((f1 w) * (f20 w)) + (3149 / 25000 : ℝ) * ((f2 w) * (f5 w))) + ((15983 / 100000 : ℝ) * ((f2 w) * (f6 w)) + ((16407 / 100000 : ℝ) * ((f2 w) * (f8 w)) + (5259 / 100000 : ℝ) * ((f2 w) * (f18 w))))) + (((1547 / 25000 : ℝ) * ((f2 w) * (f19 w)) + ((2581 / 100000 : ℝ) * ((f2 w) * ((-(cut93 w)))) + (5803 / 100000 : ℝ) * ((f2 w) * (cut94 w)))) + ((13973 / 25000 : ℝ) * ((f2 w) * (cut97 w)) + ((1599 / 25000 : ℝ) * ((f4 w) * (f19 w)) + (113 / 12500 : ℝ) * ((f4 w) * (cut94 w))))))) + (((((623 / 5000 : ℝ) * ((f5 w) * (f20 w)) + (9601 / 50000 : ℝ) * ((f6 w) * (f9 w))) + ((1193 / 20000 : ℝ) * ((f6 w) * (f10 w)) + ((4729 / 50000 : ℝ) * ((f6 w) * (f16 w)) + (721 / 6250 : ℝ) * ((f6 w) * (f20 w))))) + (((139 / 12500 : ℝ) * ((f6 w) * ((-(cut0 w)))) + (2007 / 50000 : ℝ) * ((f6 w) * ((-(cut45 w))))) + ((857 / 50000 : ℝ) * ((f6 w) * (cut84 w)) + ((479 / 25000 : ℝ) * ((f6 w) * (cut88 w)) + (497 / 50000 : ℝ) * ((f7 w) * (f13 w)))))) + ((((31 / 20000 : ℝ) * ((f7 w) * (cut88 w)) + (1817 / 25000 : ℝ) * ((f7 w) * (cut94 w))) + ((14 / 3125 : ℝ) * ((f8 w) * (f13 w)) + ((14937 / 100000 : ℝ) * ((f8 w) * (f16 w)) + (297 / 6250 : ℝ) * ((f8 w) * (f19 w))))) + (((7831 / 50000 : ℝ) * ((f8 w) * (f20 w)) + ((3187 / 25000 : ℝ) * ((f8 w) * (cut94 w)) + (6603 / 50000 : ℝ) * ((f9 w) * (f9 w)))) + ((1901 / 50000 : ℝ) * ((f9 w) * (f13 w)) + ((3767 / 25000 : ℝ) * ((f9 w) * (f20 w)) + (2019 / 20000 : ℝ) * ((f9 w) * (cut94 w)))))))) + ((((((11613 / 100000 : ℝ) * ((f9 w) * (cut97 w)) + (15687 / 100000 : ℝ) * ((f10 w) * (f10 w))) + ((10321 / 100000 : ℝ) * ((f10 w) * (f13 w)) + ((2569 / 25000 : ℝ) * ((f10 w) * (f14 w)) + (129 / 12500 : ℝ) * ((f10 w) * (f19 w))))) + (((387 / 100000 : ℝ) * ((f10 w) * ((-(cut91 w)))) + (4927 / 100000 : ℝ) * ((f10 w) * (cut94 w))) + ((5849 / 12500 : ℝ) * ((f10 w) * (cut97 w)) + ((887 / 50000 : ℝ) * ((f12 w) * (f14 w)) + (863 / 12500 : ℝ) * ((f12 w) * (f15 w)))))) + ((((6203 / 100000 : ℝ) * ((f12 w) * (cut84 w)) + (11319 / 100000 : ℝ) * ((f13 w) * (f17 w))) + ((681 / 50000 : ℝ) * ((f13 w) * ((-(cut0 w)))) + ((10887 / 50000 : ℝ) * ((f13 w) * ((-(cut45 w)))) + (2759 / 100000 : ℝ) * ((f13 w) * ((-(cut85 w))))))) + (((9 / 20000 : ℝ) * ((f14 w) * (f14 w)) + ((671 / 6250 : ℝ) * ((f14 w) * (cut84 w)) + (6777 / 100000 : ℝ) * ((f15 w) * (cut84 w)))) + ((3651 / 50000 : ℝ) * ((f15 w) * ((-(cut85 w)))) + ((43 / 2000 : ℝ) * ((f16 w) * ((-(cut76 w)))) + (1357 / 50000 : ℝ) * ((f17 w) * (f17 w))))))) + (((((653 / 5000 : ℝ) * ((f17 w) * (f19 w)) + (10873 / 100000 : ℝ) * ((f17 w) * (cut94 w))) + ((259 / 3125 : ℝ) * ((f19 w) * ((-(cut85 w)))) + ((44571 / 100000 : ℝ) * ((f19 w) * (cut97 w)) + (449 / 25000 : ℝ) * ((f20 w) * ((-(cut0 w))))))) + (((1643 / 100000 : ℝ) * ((f20 w) * ((-(cut76 w)))) + ((6751 / 100000 : ℝ) * ((f20 w) * ((-(cut85 w)))) + (2851 / 25000 : ℝ) * (((-(cut0 w))) * (cut94 w)))) + ((1607 / 50000 : ℝ) * (((-(cut0 w))) * (cut97 w)) + ((9509 / 100000 : ℝ) * (((-(cut45 w))) * (cut84 w)) + (34453 / 100000 : ℝ) * (((-(cut45 w))) * (cut97 w)))))) + ((((1141 / 100000 : ℝ) * ((cut84 w) * (cut84 w)) + (7967 / 50000 : ℝ) * ((cut84 w) * (cut94 w))) + ((3699 / 25000 : ℝ) * ((cut84 w) * (cut97 w)) + ((14089 / 100000 : ℝ) * (((-(cut85 w))) * (cut94 w)) + (43 / 100000 : ℝ) * (((((7 * (w 0) + (-4) * (w 1)) + (8 * (w 2) + ((-7) * (w 3) + 2 * (w 4)))) + (((-6) * (w 5) + (8 * (w 6) + w 7)) + ((-5) * (w 8) + ((-(w 9)) + 5 * (w 10)))))) ^ 2)))) + (((5351 / 6400000 : ℝ) * (w 0 * w 0) + ((6623 / 3200000 : ℝ) * (w 0 * w 1) + (5231 / 3200000 : ℝ) * (w 0 * w 2))) + ((7023 / 3200000 : ℝ) * (w 0 * w 3) + ((5943 / 3200000 : ℝ) * (w 0 * w 4) + (6899 / 3200000 : ℝ) * (w 0 * w 5)))))))) + (((((((5243 / 3200000 : ℝ) * (w 0 * w 6) + (6067 / 3200000 : ℝ) * (w 0 * w 7)) + ((6743 / 3200000 : ℝ) * (w 0 * w 8) + ((6283 / 3200000 : ℝ) * (w 0 * w 9) + (5583 / 3200000 : ℝ) * (w 0 * w 10)))) + (((6123 / 3200000 : ℝ) * (w 0 * w 11) + (6147 / 3200000 : ℝ) * (w 0 * w 12)) + ((239 / 256000 : ℝ) * (w 1 * w 1) + ((6727 / 3200000 : ℝ) * (w 1 * w 2) + (1147 / 640000 : ℝ) * (w 1 * w 3))))) + ((((1251 / 640000 : ℝ) * (w 1 * w 4) + (5739 / 3200000 : ℝ) * (w 1 * w 5)) + ((6643 / 3200000 : ℝ) * (w 1 * w 6) + ((6187 / 3200000 : ℝ) * (w 1 * w 7) + (231 / 128000 : ℝ) * (w 1 * w 8)))) + (((1223 / 640000 : ℝ) * (w 1 * w 9) + ((6471 / 3200000 : ℝ) * (w 1 * w 10) + (6211 / 3200000 : ℝ) * (w 1 * w 11))) + ((6139 / 3200000 : ℝ) * (w 1 * w 12) + ((5111 / 6400000 : ℝ) * (w 2 * w 2) + (7127 / 3200000 : ℝ) * (w 2 * w 3)))))) + (((((5919 / 3200000 : ℝ) * (w 2 * w 4) + (6971 / 3200000 : ℝ) * (w 2 * w 5)) + ((5059 / 3200000 : ℝ) * (w 2 * w 6) + ((6011 / 3200000 : ℝ) * (w 2 * w 7) + (1363 / 640000 : ℝ) * (w 2 * w 8)))) + (((6323 / 3200000 : ℝ) * (w 2 * w 9) + (5527 / 3200000 : ℝ) * (w 2 * w 10)) + ((6131 / 3200000 : ℝ) * (w 2 * w 11) + ((6187 / 3200000 : ℝ) * (w 2 * w 12) + (5367 / 6400000 : ℝ) * (w 3 * w 3))))) + ((((6399 / 3200000 : ℝ) * (w 3 * w 4) + (1087 / 640000 : ℝ) * (w 3 * w 5)) + ((7043 / 3200000 : ℝ) * (w 3 * w 6) + ((6267 / 3200000 : ℝ) * (w 3 * w 7) + (5567 / 3200000 : ℝ) * (w 3 * w 8)))) + (((6099 / 3200000 : ℝ) * (w 3 * w 9) + ((271 / 128000 : ℝ) * (w 3 * w 10) + (6131 / 3200000 : ℝ) * (w 3 * w 11))) + ((6187 / 3200000 : ℝ) * (w 3 * w 12) + ((6151 / 6400000 : ℝ) * (w 4 * w 4) + (6371 / 3200000 : ℝ) * (w 4 * w 5))))))) + ((((((5931 / 3200000 : ℝ) * (w 4 * w 6) + (6147 / 3200000 : ℝ) * (w 4 * w 7)) + ((6343 / 3200000 : ℝ) * (w 4 * w 8) + ((6203 / 3200000 : ℝ) * (w 4 * w 9) + (6047 / 3200000 : ℝ) * (w 4 * w 10)))) + (((6139 / 3200000 : ℝ) * (w 4 * w 11) + (1239 / 640000 : ℝ) * (w 4 * w 12)) + ((5567 / 6400000 : ℝ) * (w 5 * w 5) + ((7047 / 3200000 : ℝ) * (w 5 * w 6) + (6271 / 3200000 : ℝ) * (w 5 * w 7))))) + ((((5763 / 3200000 : ℝ) * (w 5 * w 8) + (6039 / 3200000 : ℝ) * (w 5 * w 9)) + ((6683 / 3200000 : ℝ) * (w 5 * w 10) + ((1227 / 640000 : ℝ) * (w 5 * w 11) + (6191 / 3200000 : ℝ) * (w 5 * w 12)))) + (((5199 / 6400000 : ℝ) * (w 6 * w 6) + ((1211 / 640000 : ℝ) * (w 6 * w 7) + (6891 / 3200000 : ℝ) * (w 6 * w 8))) + ((6271 / 3200000 : ℝ) * (w 6 * w 9) + ((5507 / 3200000 : ℝ) * (w 6 * w 10) + (247 / 128000 : ℝ) * (w 6 * w 11)))))) + (((((6167 / 3200000 : ℝ) * (w 6 * w 12) + (6143 / 6400000 : ℝ) * (w 7 * w 7)) + ((251 / 128000 : ℝ) * (w 7 * w 8) + ((1227 / 640000 : ℝ) * (w 7 * w 9) + (6107 / 3200000 : ℝ) * (w 7 * w 10)))) + (((6199 / 3200000 : ℝ) * (w 7 * w 11) + ((6223 / 3200000 : ℝ) * (w 7 * w 12) + (5767 / 6400000 : ℝ) * (w 8 * w 8))) + ((243 / 128000 : ℝ) * (w 8 * w 9) + ((6591 / 3200000 : ℝ) * (w 8 * w 10) + (6139 / 3200000 : ℝ) * (w 8 * w 11))))) + ((((6163 / 3200000 : ℝ) * (w 8 * w 12) + (6127 / 6400000 : ℝ) * (w 9 * w 9)) + ((6259 / 3200000 : ℝ) * (w 9 * w 10) + ((6159 / 3200000 : ℝ) * (w 9 * w 11) + (6247 / 3200000 : ℝ) * (w 9 * w 12)))) + (((1163 / 1280000 : ℝ) * (w 10 * w 10) + ((6131 / 3200000 : ℝ) * (w 10 * w 11) + (6219 / 3200000 : ℝ) * (w 10 * w 12))) + ((1251 / 1280000 : ℝ) * (w 11 * w 11) + ((6151 / 3200000 : ℝ) * (w 11 * w 12) + (247 / 256000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h20)) (mul_nonneg (by norm_num) (mul_nonneg h2 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h34)) (mul_nonneg (by norm_num) (mul_nonneg h2 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h39)) (mul_nonneg (by norm_num) (mul_nonneg h2 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h47)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (mul_nonneg (by norm_num) (mul_nonneg h15 h44)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h44))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h39)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h39)) (mul_nonneg (by norm_num) (mul_nonneg h20 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h29)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h44)) (mul_nonneg (by norm_num) (mul_nonneg h22 h22)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h44)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h47)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h41)) (mul_nonneg (by norm_num) (mul_nonneg h23 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h27)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h37)) (mul_nonneg (by norm_num) (mul_nonneg h26 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h26 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (mul_nonneg (by norm_num) (mul_nonneg h28 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (mul_nonneg (by norm_num) (mul_nonneg h30 h30))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h47)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (mul_nonneg (by norm_num) (mul_nonneg h34 h44)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (mul_nonneg (by norm_num) (mul_nonneg h35 h47)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h44)) square0))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, cut97, take093_0, take093_1, take093_2, take093_3, take093_4, take093_5, take093_6, take093_7, take093_8, take093_9, take093_10, take093_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take093_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take093_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take093_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take093_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take093_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take093_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take093_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take093_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take093_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take093_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take093_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take093_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell093
end E128Session82f0.QFull
