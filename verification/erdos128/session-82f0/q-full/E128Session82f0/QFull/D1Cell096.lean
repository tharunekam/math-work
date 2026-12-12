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

def take096_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 10)))

def take096_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))

def take096_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))

def take096_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take096_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take096_5 (w : W) : W := fun i => match i.val with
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
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))
  | _ => w 12

def take096_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 2 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take096_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take096_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell096 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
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
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (_h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ cut92 w)
    (_h43 : 0 ≤ (-(cut93 w)))
    (h44 : 0 ≤ (-(cut94 w)))
    (h45 : 0 ≤ cut98 w)
    (_h46 : 0 ≤ (-(cut99 w)))
    (h47 : 0 ≤ cut100 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 10))) := by
    calc
      0 ≤ (f5 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut100 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap0 : ∀ i, 0 ≤ take096_0 w i ∧ take096_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take096_0 w) = mass w / 2 := by
    norm_num [mass, take096_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + (f5 w + (1 / 2 : ℝ) * (f6 w))) + (((1 / 2 : ℝ) * ((-(cut93 w))) + (1 / 2 : ℝ) * ((-(cut94 w)))) + ((1 / 2 : ℝ) * (cut100 w) + w 2))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut98 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap1 : ∀ i, 0 ≤ take096_1 w i ∧ take096_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take096_1 w) = mass w / 2 := by
    norm_num [mass, take096_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + (f5 w + (1 / 2 : ℝ) * (f6 w))) + ((1 / 2 : ℝ) * ((-(cut93 w))) + ((1 / 2 : ℝ) * ((-(cut94 w))) + (1 / 2 : ℝ) * (cut100 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))) := by
    calc
      0 ≤ (cut100 w + (w 2 + w 3)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap2 : ∀ i, 0 ≤ take096_2 w i ∧ take096_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take096_2 w) = mass w / 2 := by
    norm_num [mass, take096_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f6 w)) + ((1 / 2 : ℝ) * (f7 w) + (1 / 2 : ℝ) * (f18 w))) + (((1 / 2 : ℝ) * ((-(cut45 w))) + (1 / 2 : ℝ) * (cut92 w)) + ((1 / 2 : ℝ) * (cut100 w) + (1 / 2 : ℝ) * (w 10)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap3 : ∀ i, 0 ≤ take096_3 w i ∧ take096_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take096_3 w) = mass w / 2 := by
    norm_num [mass, take096_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap4 : ∀ i, 0 ≤ take096_4 w i ∧ take096_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take096_4 w) = mass w / 2 := by
    norm_num [mass, take096_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut94 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap5 : ∀ i, 0 ≤ take096_5 w i ∧ take096_5 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take096_5 w) = mass w / 2 := by
    norm_num [mass, take096_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (2 * (f18 w) + ((-(cut94 w)) + cut98 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut100 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap6 : ∀ i, 0 ≤ take096_6 w i ∧ take096_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take096_6 w) = mass w / 2 := by
    norm_num [mass, take096_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut85 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + (f18 w + ((-(cut94 w)) + cut100 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap7 : ∀ i, 0 ≤ take096_7 w i ∧ take096_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take096_7 w) = mass w / 2 := by
    norm_num [mass, take096_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi8 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((3 / 4 : ℝ) * (f2 w) + ((3 / 4 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f20 w))) + (((1 / 4 : ℝ) * ((-(cut93 w))) + (1 / 4 : ℝ) * ((-(cut94 w)))) + ((3 / 4 : ℝ) * (cut100 w) + (1 / 16 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap8 : ∀ i, 0 ≤ take096_8 w i ∧ take096_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take096_8 w) = mass w / 2 := by
    norm_num [mass, take096_8] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((13 / 100 : ℝ) * (energy (take096_0 w)) + (3 / 40 : ℝ) * (energy (take096_1 w))) + ((1 / 8 : ℝ) * (energy (take096_2 w)) + (229 / 500 : ℝ) * (energy (take096_3 w)))) + (((7 / 1000 : ℝ) * (energy (take096_4 w)) + (27 / 500 : ℝ) * (energy (take096_5 w))) + ((1 / 50 : ℝ) * (energy (take096_6 w)) + ((13 / 200 : ℝ) * (energy (take096_7 w)) + (33 / 500 : ℝ) * (energy (take096_8 w)))))) := by
    calc
      0 ≤ ((((((((19 / 500 : ℝ) * ((w 0) * (f14 w)) + (7 / 250 : ℝ) * ((w 0) * (f19 w))) + ((19 / 500 : ℝ) * ((w 0) * (f20 w)) + ((113 / 1000 : ℝ) * ((w 2) * (f2 w)) + (7 / 250 : ℝ) * ((w 2) * (f6 w))))) + (((7 / 250 : ℝ) * ((w 2) * (f14 w)) + (17 / 200 : ℝ) * ((w 2) * (cut88 w))) + ((19 / 500 : ℝ) * ((w 5) * ((-(cut85 w)))) + ((51 / 500 : ℝ) * ((w 11) * (cut100 w)) + (17 / 1000 : ℝ) * ((w 12) * (f20 w)))))) + ((((4 / 125 : ℝ) * ((f1 w) * (f2 w)) + (27 / 200 : ℝ) * ((f2 w) * (f2 w))) + ((109 / 500 : ℝ) * ((f2 w) * (f10 w)) + ((179 / 1000 : ℝ) * ((f2 w) * (f14 w)) + (19 / 1000 : ℝ) * ((f2 w) * (f15 w))))) + (((27 / 1000 : ℝ) * ((f2 w) * (f16 w)) + (367 / 1000 : ℝ) * ((f2 w) * (f19 w))) + ((9 / 1000 : ℝ) * ((f2 w) * (f20 w)) + ((197 / 1000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + (179 / 1000 : ℝ) * ((f2 w) * (cut92 w))))))) + (((((523 / 1000 : ℝ) * ((f2 w) * ((-(cut94 w)))) + (51 / 200 : ℝ) * ((f2 w) * (cut100 w))) + ((9 / 250 : ℝ) * ((f3 w) * (f20 w)) + ((7 / 100 : ℝ) * ((f5 w) * (f12 w)) + (79 / 1000 : ℝ) * ((f5 w) * (f13 w))))) + (((91 / 250 : ℝ) * ((f5 w) * (f14 w)) + (1 / 500 : ℝ) * ((f5 w) * (f15 w))) + ((331 / 1000 : ℝ) * ((f5 w) * (f18 w)) + ((27 / 125 : ℝ) * ((f5 w) * (f20 w)) + (1 / 500 : ℝ) * ((f5 w) * ((-(cut45 w)))))))) + ((((41 / 250 : ℝ) * ((f5 w) * ((-(cut94 w)))) + (221 / 1000 : ℝ) * ((f6 w) * (f6 w))) + ((11 / 200 : ℝ) * ((f7 w) * (f19 w)) + ((57 / 1000 : ℝ) * ((f7 w) * (f20 w)) + (51 / 500 : ℝ) * ((f10 w) * (cut84 w))))) + (((697 / 1000 : ℝ) * ((f10 w) * (cut100 w)) + ((131 / 1000 : ℝ) * ((f12 w) * (cut92 w)) + (159 / 1000 : ℝ) * ((f12 w) * ((-(cut94 w)))))) + ((3 / 25 : ℝ) * ((f12 w) * (cut100 w)) + ((131 / 1000 : ℝ) * ((f13 w) * ((-(cut45 w)))) + (13 / 500 : ℝ) * ((f13 w) * (cut88 w)))))))) + ((((((53 / 500 : ℝ) * ((f13 w) * (cut100 w)) + (37 / 1000 : ℝ) * ((f14 w) * (f14 w))) + ((201 / 500 : ℝ) * ((f14 w) * (f18 w)) + ((137 / 500 : ℝ) * ((f14 w) * ((-(cut94 w)))) + (1 / 500 : ℝ) * ((f15 w) * ((-(cut85 w))))))) + (((7 / 250 : ℝ) * ((f15 w) * (cut88 w)) + (137 / 250 : ℝ) * ((f15 w) * (cut100 w))) + ((1 / 500 : ℝ) * ((f17 w) * (f19 w)) + ((337 / 500 : ℝ) * ((f17 w) * (cut100 w)) + (66 / 125 : ℝ) * ((f18 w) * (f19 w)))))) + ((((21 / 125 : ℝ) * ((f18 w) * (f20 w)) + (399 / 1000 : ℝ) * ((f18 w) * (cut84 w))) + ((19 / 500 : ℝ) * ((f18 w) * (cut88 w)) + ((19 / 1000 : ℝ) * ((f18 w) * (cut100 w)) + (121 / 1000 : ℝ) * ((f19 w) * (f20 w))))) + (((97 / 500 : ℝ) * ((f19 w) * ((-(cut45 w)))) + ((41 / 1000 : ℝ) * ((f19 w) * ((-(cut85 w)))) + (577 / 1000 : ℝ) * ((f19 w) * ((-(cut91 w)))))) + ((39 / 200 : ℝ) * ((f19 w) * (cut92 w)) + ((783 / 1000 : ℝ) * ((f19 w) * (cut100 w)) + (117 / 1000 : ℝ) * ((f20 w) * (f20 w))))))) + (((((19 / 50 : ℝ) * ((f20 w) * ((-(cut94 w)))) + (143 / 1000 : ℝ) * ((f20 w) * (cut100 w))) + ((89 / 200 : ℝ) * (((-(cut45 w))) * (cut84 w)) + ((13 / 1000 : ℝ) * ((cut84 w) * ((-(cut85 w)))) + (293 / 500 : ℝ) * ((cut84 w) * ((-(cut91 w))))))) + (((89 / 200 : ℝ) * ((cut84 w) * (cut92 w)) + (17 / 200 : ℝ) * ((cut84 w) * (cut98 w))) + ((13 / 1000 : ℝ) * ((cut88 w) * (cut92 w)) + ((663 / 1000 : ℝ) * ((cut88 w) * (cut100 w)) + (41 / 200 : ℝ) * (((-(cut91 w))) * (cut100 w)))))) + ((((63 / 500 : ℝ) * ((cut92 w) * (cut98 w)) + (81 / 500 : ℝ) * (((-(cut94 w))) * ((-(cut94 w))))) + ((19 / 25 : ℝ) * (((-(cut94 w))) * (cut100 w)) + ((13 / 4000 : ℝ) * (w 0 * w 0) + (51 / 8000 : ℝ) * (w 0 * w 1)))) + (((111 / 4000 : ℝ) * (w 0 * w 2) + ((57 / 8000 : ℝ) * (w 0 * w 3) + (1 / 125 : ℝ) * (w 0 * w 4))) + ((29 / 4000 : ℝ) * (w 0 * w 5) + ((7 / 800 : ℝ) * (w 0 * w 6) + (9 / 1000 : ℝ) * (w 0 * w 7)))))))) + (((((((67 / 8000 : ℝ) * (w 0 * w 8) + (27 / 4000 : ℝ) * (w 0 * w 9)) + ((31 / 4000 : ℝ) * (w 0 * w 10) + ((29 / 4000 : ℝ) * (w 0 * w 11) + (29 / 4000 : ℝ) * (w 0 * w 12)))) + (((1 / 320 : ℝ) * (w 1 * w 1) + (53 / 8000 : ℝ) * (w 1 * w 2)) + ((7 / 1000 : ℝ) * (w 1 * w 3) + ((63 / 8000 : ℝ) * (w 1 * w 4) + (13 / 1600 : ℝ) * (w 1 * w 5))))) + ((((61 / 8000 : ℝ) * (w 1 * w 6) + (71 / 8000 : ℝ) * (w 1 * w 7)) + ((33 / 4000 : ℝ) * (w 1 * w 8) + ((53 / 8000 : ℝ) * (w 1 * w 9) + (69 / 8000 : ℝ) * (w 1 * w 10)))) + (((57 / 8000 : ℝ) * (w 1 * w 11) + (13 / 1600 : ℝ) * (w 1 * w 12)) + ((179 / 2000 : ℝ) * (w 2 * w 2) + ((3 / 320 : ℝ) * (w 2 * w 3) + (37 / 4000 : ℝ) * (w 2 * w 4)))))) + (((((17 / 2000 : ℝ) * (w 2 * w 5) + (7 / 1000 : ℝ) * (w 2 * w 6)) + ((41 / 4000 : ℝ) * (w 2 * w 7) + ((9 / 1600 : ℝ) * (w 2 * w 8) + (1 / 125 : ℝ) * (w 2 * w 9)))) + (((7 / 1000 : ℝ) * (w 2 * w 10) + (13 / 2000 : ℝ) * (w 2 * w 11)) + ((11 / 2000 : ℝ) * (w 2 * w 12) + ((39 / 8000 : ℝ) * (w 3 * w 3) + (69 / 8000 : ℝ) * (w 3 * w 4))))) + ((((887 / 8000 : ℝ) * (w 3 * w 5) + (59 / 8000 : ℝ) * (w 3 * w 6)) + ((69 / 8000 : ℝ) * (w 3 * w 7) + ((3 / 500 : ℝ) * (w 3 * w 8) + (67 / 8000 : ℝ) * (w 3 * w 9)))) + (((51 / 8000 : ℝ) * (w 3 * w 10) + ((11 / 1600 : ℝ) * (w 3 * w 11) + (47 / 8000 : ℝ) * (w 3 * w 12))) + ((3 / 800 : ℝ) * (w 4 * w 4) + ((27 / 4000 : ℝ) * (w 4 * w 5) + (1 / 160 : ℝ) * (w 4 * w 6))))))) + ((((((13 / 2000 : ℝ) * (w 4 * w 7) + (47 / 8000 : ℝ) * (w 4 * w 8)) + ((33 / 4000 : ℝ) * (w 4 * w 9) + ((29 / 4000 : ℝ) * (w 4 * w 10) + (23 / 4000 : ℝ) * (w 4 * w 11)))) + (((31 / 4000 : ℝ) * (w 4 * w 12) + (3 / 1000 : ℝ) * (w 5 * w 5)) + ((3 / 400 : ℝ) * (w 5 * w 6) + ((27 / 4000 : ℝ) * (w 5 * w 7) + (57 / 8000 : ℝ) * (w 5 * w 8))))) + ((((3 / 400 : ℝ) * (w 5 * w 9) + (13 / 2000 : ℝ) * (w 5 * w 10)) + ((1 / 125 : ℝ) * (w 5 * w 11) + ((7 / 1000 : ℝ) * (w 5 * w 12) + (9 / 2000 : ℝ) * (w 6 * w 6)))) + (((21 / 4000 : ℝ) * (w 6 * w 7) + ((69 / 8000 : ℝ) * (w 6 * w 8) + (3 / 500 : ℝ) * (w 6 * w 9))) + ((1 / 125 : ℝ) * (w 6 * w 10) + ((3 / 400 : ℝ) * (w 6 * w 11) + (17 / 2000 : ℝ) * (w 6 * w 12)))))) + (((((11 / 4000 : ℝ) * (w 7 * w 7) + (11 / 1600 : ℝ) * (w 7 * w 8)) + ((37 / 4000 : ℝ) * (w 7 * w 9) + ((21 / 4000 : ℝ) * (w 7 * w 10) + (31 / 4000 : ℝ) * (w 7 * w 11)))) + (((31 / 4000 : ℝ) * (w 7 * w 12) + (41 / 8000 : ℝ) * (w 8 * w 8)) + ((53 / 8000 : ℝ) * (w 8 * w 9) + ((61 / 8000 : ℝ) * (w 8 * w 10) + (13 / 1600 : ℝ) * (w 8 * w 11))))) + ((((13 / 1600 : ℝ) * (w 8 * w 12) + (9 / 2000 : ℝ) * (w 9 * w 9)) + ((7 / 1000 : ℝ) * (w 9 * w 10) + ((3 / 400 : ℝ) * (w 9 * w 11) + (13 / 2000 : ℝ) * (w 9 * w 12)))) + (((7 / 2000 : ℝ) * (w 10 * w 10) + ((3 / 400 : ℝ) * (w 10 * w 11) + (3 / 400 : ℝ) * (w 10 * w 12))) + ((1 / 250 : ℝ) * (w 11 * w 11) + ((1 / 125 : ℝ) * (w 11 * w 12) + (1 / 250 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h27)) (mul_nonneg (by norm_num) (mul_nonneg h0 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h15)) (mul_nonneg (by norm_num) (mul_nonneg h2 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h27)) (mul_nonneg (by norm_num) (mul_nonneg h2 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h47)) (mul_nonneg (by norm_num) (mul_nonneg h12 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h27)) (mul_nonneg (by norm_num) (mul_nonneg h15 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (mul_nonneg (by norm_num) (mul_nonneg h15 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h25)) (mul_nonneg (by norm_num) (mul_nonneg h18 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h27)) (mul_nonneg (by norm_num) (mul_nonneg h18 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h44)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h42)) (mul_nonneg (by norm_num) (mul_nonneg h25 h44)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h26 h39)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h47)) (mul_nonneg (by norm_num) (mul_nonneg h27 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h44)) (mul_nonneg (by norm_num) (mul_nonneg h28 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h39)) (mul_nonneg (by norm_num) (mul_nonneg h28 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h47)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (mul_nonneg (by norm_num) (mul_nonneg h31 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h47)) (mul_nonneg (by norm_num) (mul_nonneg h32 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h47)) (mul_nonneg (by norm_num) (mul_nonneg h33 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h44)) (mul_nonneg (by norm_num) (mul_nonneg h33 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h38)) (mul_nonneg (by norm_num) (mul_nonneg h37 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h42)) (mul_nonneg (by norm_num) (mul_nonneg h37 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h47)) (mul_nonneg (by norm_num) (mul_nonneg h41 h47)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h45)) (mul_nonneg (by norm_num) (mul_nonneg h44 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h44 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100, take096_0, take096_1, take096_2, take096_3, take096_4, take096_5, take096_6, take096_7, take096_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take096_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take096_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take096_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take096_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take096_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take096_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take096_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take096_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take096_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell096
end E128Session82f0.QFull
