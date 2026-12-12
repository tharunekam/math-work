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

def take095_0 (w : W) : W := fun i => match i.val with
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

def take095_1 (w : W) : W := fun i => match i.val with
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

def take095_2 (w : W) : W := fun i => match i.val with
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

def take095_3 (w : W) : W := fun i => match i.val with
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

def take095_4 (w : W) : W := fun i => match i.val with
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

def take095_5 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take095_6 (w : W) : W := fun i => match i.val with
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

def take095_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take095_8 (w : W) : W := fun i => match i.val with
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

def take095_9 (w : W) : W := fun i => match i.val with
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

def take095_10 (w : W) : W := fun i => match i.val with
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

def take095_11 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take095_12 (w : W) : W := fun i => match i.val with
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

def take095_13 (w : W) : W := fun i => match i.val with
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

theorem cell095 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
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
    (h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ cut92 w)
    (h43 : 0 ≤ (-(cut93 w)))
    (h44 : 0 ≤ (-(cut94 w)))
    (h45 : 0 ≤ cut98 w)
    (h46 : 0 ≤ cut99 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap0 : ∀ i, 0 ≤ take095_0 w i ∧ take095_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take095_0 w) = mass w / 2 := by
    norm_num [mass, take095_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f4 w) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f8 w))) + (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (cut84 w)) + ((1 / 2 : ℝ) * ((-(cut85 w))) + (1 / 2 : ℝ) * (cut98 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut99 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap1 : ∀ i, 0 ≤ take095_1 w i ∧ take095_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take095_1 w) = mass w / 2 := by
    norm_num [mass, take095_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap2 : ∀ i, 0 ≤ take095_2 w i ∧ take095_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take095_2 w) = mass w / 2 := by
    norm_num [mass, take095_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap3 : ∀ i, 0 ≤ take095_3 w i ∧ take095_3 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take095_3 w) = mass w / 2 := by
    norm_num [mass, take095_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap4 : ∀ i, 0 ≤ take095_4 w i ∧ take095_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take095_4 w) = mass w / 2 := by
    norm_num [mass, take095_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + (f19 w + ((-(cut76 w)) + (-(cut85 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut99 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap5 : ∀ i, 0 ≤ take095_5 w i ∧ take095_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take095_5 w) = mass w / 2 := by
    norm_num [mass, take095_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap6 : ∀ i, 0 ≤ take095_6 w i ∧ take095_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take095_6 w) = mass w / 2 := by
    norm_num [mass, take095_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut93 w)) + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut98 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap7 : ∀ i, 0 ≤ take095_7 w i ∧ take095_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take095_7 w) = mass w / 2 := by
    norm_num [mass, take095_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut93 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut98 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap8 : ∀ i, 0 ≤ take095_8 w i ∧ take095_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take095_8 w) = mass w / 2 := by
    norm_num [mass, take095_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut45 w)) + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi9 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut98 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap9 : ∀ i, 0 ≤ take095_9 w i ∧ take095_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take095_9 w) = mass w / 2 := by
    norm_num [mass, take095_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi10 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut98 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap10 : ∀ i, 0 ≤ take095_10 w i ∧ take095_10 w i ≤ w i := by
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
  have mass10 : mass (take095_10 w) = mass w / 2 := by
    norm_num [mass, take095_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi11 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut92 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap11 : ∀ i, 0 ≤ take095_11 w i ∧ take095_11 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take095_11 w) = mass w / 2 := by
    norm_num [mass, take095_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi12 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap12 : ∀ i, 0 ≤ take095_12 w i ∧ take095_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take095_12 w) = mass w / 2 := by
    norm_num [mass, take095_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have hi13 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99] ; ring
  have cap13 : ∀ i, 0 ≤ take095_13 w i ∧ take095_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass13 : mass (take095_13 w) = mass w / 2 := by
    norm_num [mass, take095_13] ; ring
  have square0 : 0 ≤ (7087 / 1000000 : ℝ) * (((((3 * (w 0) + (-(w 1))) + (2 * (w 2) + ((-2) * (w 3) + w 4))) + (((-2) * (w 5) + (3 * (w 6) + w 7)) + ((-2) * (w 8) + (w 10 + (-(w 11))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((36197 / 500000 : ℝ) * (energy (take095_0 w)) + ((56861 / 1000000 : ℝ) * (energy (take095_1 w)) + (21323 / 250000 : ℝ) * (energy (take095_2 w)))) + (((32143 / 500000 : ℝ) * (energy (take095_3 w)) + (120449 / 1000000 : ℝ) * (energy (take095_4 w))) + ((34323 / 250000 : ℝ) * (energy (take095_5 w)) + (187253 / 1000000 : ℝ) * (energy (take095_6 w))))) + (((55043 / 1000000 : ℝ) * (energy (take095_7 w)) + ((86063 / 1000000 : ℝ) * (energy (take095_8 w)) + (31657 / 500000 : ℝ) * (energy (take095_9 w)))) + (((1 / 100000 : ℝ) * (energy (take095_10 w)) + (15513 / 1000000 : ℝ) * (energy (take095_11 w))) + ((9001 / 250000 : ℝ) * (energy (take095_12 w)) + (10113 / 500000 : ℝ) * (energy (take095_13 w)))))) := by
    calc
      0 ≤ ((((((((1141 / 1000000 : ℝ) * ((w 0) * (f2 w)) + (1813 / 250000 : ℝ) * ((w 0) * (f4 w))) + ((80907 / 500000 : ℝ) * ((w 0) * (f6 w)) + ((11313 / 125000 : ℝ) * ((w 0) * (f10 w)) + (23481 / 1000000 : ℝ) * ((w 2) * (f18 w))))) + (((6761 / 250000 : ℝ) * ((w 2) * ((-(cut93 w)))) + (20309 / 200000 : ℝ) * ((w 2) * (cut99 w))) + ((15331 / 1000000 : ℝ) * ((f2 w) * (f2 w)) + ((254109 / 1000000 : ℝ) * ((f2 w) * (f3 w)) + (82641 / 1000000 : ℝ) * ((f2 w) * (f4 w)))))) + ((((54351 / 500000 : ℝ) * ((f2 w) * (f5 w)) + (1993 / 1000000 : ℝ) * ((f2 w) * (f8 w))) + ((15811 / 200000 : ℝ) * ((f2 w) * (f9 w)) + ((94607 / 500000 : ℝ) * ((f2 w) * (f13 w)) + (18623 / 250000 : ℝ) * ((f2 w) * ((-(cut85 w))))))) + (((36023 / 500000 : ℝ) * ((f2 w) * ((-(cut93 w)))) + ((3637 / 62500 : ℝ) * ((f2 w) * ((-(cut94 w)))) + (68489 / 1000000 : ℝ) * ((f2 w) * (cut98 w)))) + ((225779 / 1000000 : ℝ) * ((f2 w) * (cut99 w)) + ((11527 / 200000 : ℝ) * ((f4 w) * (f20 w)) + (61749 / 1000000 : ℝ) * ((f4 w) * (cut92 w))))))) + (((((15431 / 1000000 : ℝ) * ((f6 w) * (f9 w)) + (27519 / 250000 : ℝ) * ((f6 w) * (f13 w))) + ((47203 / 500000 : ℝ) * ((f6 w) * (f16 w)) + ((27877 / 500000 : ℝ) * ((f6 w) * (f17 w)) + (46671 / 500000 : ℝ) * ((f6 w) * (f20 w))))) + (((279 / 100000 : ℝ) * ((f6 w) * (cut92 w)) + (1759 / 12500 : ℝ) * ((f7 w) * (f19 w))) + ((100529 / 1000000 : ℝ) * ((f8 w) * (f14 w)) + ((11741 / 62500 : ℝ) * ((f8 w) * (f20 w)) + (18213 / 200000 : ℝ) * ((f8 w) * (cut88 w)))))) + ((((827 / 8000 : ℝ) * ((f8 w) * ((-(cut91 w)))) + (16739 / 250000 : ℝ) * ((f8 w) * (cut98 w))) + ((11933 / 500000 : ℝ) * ((f9 w) * (f20 w)) + ((66043 / 500000 : ℝ) * ((f9 w) * ((-(cut89 w)))) + (7189 / 200000 : ℝ) * ((f9 w) * (cut99 w))))) + (((613 / 250000 : ℝ) * ((f10 w) * (f10 w)) + ((1911 / 500000 : ℝ) * ((f10 w) * (f13 w)) + (23637 / 200000 : ℝ) * ((f10 w) * (cut84 w)))) + ((12697 / 1000000 : ℝ) * ((f10 w) * (cut92 w)) + ((102813 / 1000000 : ℝ) * ((f10 w) * (cut98 w)) + (198431 / 500000 : ℝ) * ((f10 w) * (cut99 w)))))))) + ((((((659 / 250000 : ℝ) * ((f12 w) * (f15 w)) + (6189 / 250000 : ℝ) * ((f12 w) * (cut84 w))) + ((5727 / 125000 : ℝ) * ((f13 w) * (f17 w)) + ((89523 / 1000000 : ℝ) * ((f13 w) * (f18 w)) + (15673 / 200000 : ℝ) * ((f13 w) * ((-(cut85 w))))))) + (((4531 / 200000 : ℝ) * ((f14 w) * (f15 w)) + (93121 / 1000000 : ℝ) * ((f14 w) * (cut84 w))) + ((3727 / 125000 : ℝ) * ((f14 w) * ((-(cut93 w)))) + ((28467 / 1000000 : ℝ) * ((f14 w) * ((-(cut94 w)))) + (2357 / 500000 : ℝ) * ((f15 w) * (f15 w)))))) + ((((61667 / 500000 : ℝ) * ((f15 w) * ((-(cut85 w)))) + (106761 / 500000 : ℝ) * ((f16 w) * (f19 w))) + ((331 / 25000 : ℝ) * ((f17 w) * (f17 w)) + ((1031 / 100000 : ℝ) * ((f17 w) * (f18 w)) + (26073 / 1000000 : ℝ) * ((f17 w) * ((-(cut93 w))))))) + (((73183 / 1000000 : ℝ) * ((f17 w) * (cut99 w)) + ((15629 / 1000000 : ℝ) * ((f18 w) * (cut84 w)) + (20847 / 250000 : ℝ) * ((f19 w) * ((-(cut45 w)))))) + ((59429 / 500000 : ℝ) * ((f19 w) * ((-(cut85 w)))) + ((319 / 25000 : ℝ) * ((f19 w) * (cut98 w)) + (287993 / 1000000 : ℝ) * ((f19 w) * (cut99 w))))))) + (((((49479 / 500000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (6167 / 200000 : ℝ) * ((f20 w) * (cut84 w))) + ((1067 / 8000 : ℝ) * (((-(cut0 w))) * (cut92 w)) + ((223647 / 1000000 : ℝ) * (((-(cut45 w))) * ((-(cut94 w)))) + (99 / 31250 : ℝ) * ((cut84 w) * (cut84 w))))) + (((193993 / 1000000 : ℝ) * ((cut84 w) * ((-(cut91 w)))) + (809 / 10000 : ℝ) * (((-(cut85 w))) * (cut92 w))) + ((1439 / 200000 : ℝ) * (((-(cut89 w))) * ((-(cut89 w)))) + ((69489 / 1000000 : ℝ) * (((-(cut91 w))) * ((-(cut93 w)))) + (84743 / 1000000 : ℝ) * (((-(cut91 w))) * (cut99 w)))))) + ((((35667 / 1000000 : ℝ) * (((-(cut94 w))) * ((-(cut94 w)))) + (69367 / 250000 : ℝ) * (((-(cut94 w))) * (cut99 w))) + ((6553 / 31250 : ℝ) * ((cut98 w) * (cut99 w)) + ((7087 / 1000000 : ℝ) * (((((3 * (w 0) + (-(w 1))) + (2 * (w 2) + ((-2) * (w 3) + w 4))) + (((-2) * (w 5) + (3 * (w 6) + w 7)) + ((-2) * (w 8) + (w 10 + (-(w 11))))))) ^ 2) + (1017 / 64000000 : ℝ) * (w 0 * w 0)))) + (((1117 / 32000000 : ℝ) * (w 0 * w 1) + ((1013 / 32000000 : ℝ) * (w 0 * w 2) + (49 / 1280000 : ℝ) * (w 0 * w 3))) + ((1133 / 32000000 : ℝ) * (w 0 * w 4) + ((1237 / 32000000 : ℝ) * (w 0 * w 5) + (9 / 256000 : ℝ) * (w 0 * w 6)))))))) + (((((((233 / 6400000 : ℝ) * (w 0 * w 7) + (1289 / 32000000 : ℝ) * (w 0 * w 8)) + ((1093 / 32000000 : ℝ) * (w 0 * w 9) + ((1093 / 32000000 : ℝ) * (w 0 * w 10) + (1193 / 32000000 : ℝ) * (w 0 * w 11)))) + (((1173 / 32000000 : ℝ) * (w 0 * w 12) + (1089 / 64000000 : ℝ) * (w 1 * w 1)) + ((1177 / 32000000 : ℝ) * (w 1 * w 2) + ((1101 / 32000000 : ℝ) * (w 1 * w 3) + (1169 / 32000000 : ℝ) * (w 1 * w 4))))) + ((((1177 / 32000000 : ℝ) * (w 1 * w 5) + (1257 / 32000000 : ℝ) * (w 1 * w 6)) + ((1201 / 32000000 : ℝ) * (w 1 * w 7) + ((1133 / 32000000 : ℝ) * (w 1 * w 8) + (1129 / 32000000 : ℝ) * (w 1 * w 9)))) + (((1193 / 32000000 : ℝ) * (w 1 * w 10) + ((1197 / 32000000 : ℝ) * (w 1 * w 11) + (1113 / 32000000 : ℝ) * (w 1 * w 12))) + ((1137 / 64000000 : ℝ) * (w 2 * w 2) + ((1253 / 32000000 : ℝ) * (w 2 * w 3) + (1129 / 32000000 : ℝ) * (w 2 * w 4)))))) + (((((1201 / 32000000 : ℝ) * (w 2 * w 5) + (41 / 1280000 : ℝ) * (w 2 * w 6)) + ((1193 / 32000000 : ℝ) * (w 2 * w 7) + ((1189 / 32000000 : ℝ) * (w 2 * w 8) + (1153 / 32000000 : ℝ) * (w 2 * w 9)))) + (((237 / 6400000 : ℝ) * (w 2 * w 10) + (1157 / 32000000 : ℝ) * (w 2 * w 11)) + ((1169 / 32000000 : ℝ) * (w 2 * w 12) + ((1113 / 64000000 : ℝ) * (w 3 * w 3) + (1181 / 32000000 : ℝ) * (w 3 * w 4))))) + ((((1157 / 32000000 : ℝ) * (w 3 * w 5) + (1237 / 32000000 : ℝ) * (w 3 * w 6)) + ((1213 / 32000000 : ℝ) * (w 3 * w 7) + ((1113 / 32000000 : ℝ) * (w 3 * w 8) + (1141 / 32000000 : ℝ) * (w 3 * w 9)))) + (((1237 / 32000000 : ℝ) * (w 3 * w 10) + ((1113 / 32000000 : ℝ) * (w 3 * w 11) + (1157 / 32000000 : ℝ) * (w 3 * w 12))) + ((237 / 12800000 : ℝ) * (w 4 * w 4) + ((49 / 1280000 : ℝ) * (w 4 * w 5) + (229 / 6400000 : ℝ) * (w 4 * w 6))))))) + ((((((1153 / 32000000 : ℝ) * (w 4 * w 7) + (1181 / 32000000 : ℝ) * (w 4 * w 8)) + ((1177 / 32000000 : ℝ) * (w 4 * w 9) + ((1209 / 32000000 : ℝ) * (w 4 * w 10) + (1181 / 32000000 : ℝ) * (w 4 * w 11)))) + (((1129 / 32000000 : ℝ) * (w 4 * w 12) + (1073 / 64000000 : ℝ) * (w 5 * w 5)) + ((1217 / 32000000 : ℝ) * (w 5 * w 6) + ((1193 / 32000000 : ℝ) * (w 5 * w 7) + (1093 / 32000000 : ℝ) * (w 5 * w 8))))) + ((((1217 / 32000000 : ℝ) * (w 5 * w 9) + (237 / 6400000 : ℝ) * (w 5 * w 10)) + ((9 / 256000 : ℝ) * (w 5 * w 11) + ((1169 / 32000000 : ℝ) * (w 5 * w 12) + (1041 / 64000000 : ℝ) * (w 6 * w 6)))) + (((1081 / 32000000 : ℝ) * (w 6 * w 7) + ((1269 / 32000000 : ℝ) * (w 6 * w 8) + (1169 / 32000000 : ℝ) * (w 6 * w 9))) + ((221 / 6400000 : ℝ) * (w 6 * w 10) + ((1173 / 32000000 : ℝ) * (w 6 * w 11) + (1217 / 32000000 : ℝ) * (w 6 * w 12)))))) + (((((1121 / 64000000 : ℝ) * (w 7 * w 7) + (1181 / 32000000 : ℝ) * (w 7 * w 8)) + ((1177 / 32000000 : ℝ) * (w 7 * w 9) + ((1177 / 32000000 : ℝ) * (w 7 * w 10) + (1181 / 32000000 : ℝ) * (w 7 * w 11)))) + (((1129 / 32000000 : ℝ) * (w 7 * w 12) + (1113 / 64000000 : ℝ) * (w 8 * w 8)) + ((1173 / 32000000 : ℝ) * (w 8 * w 9) + ((1141 / 32000000 : ℝ) * (w 8 * w 10) + (1113 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((1189 / 32000000 : ℝ) * (w 8 * w 12) + (221 / 12800000 : ℝ) * (w 9 * w 9)) + ((253 / 6400000 : ℝ) * (w 9 * w 10) + ((1173 / 32000000 : ℝ) * (w 9 * w 11) + (237 / 6400000 : ℝ) * (w 9 * w 12)))) + (((1169 / 64000000 : ℝ) * (w 10 * w 10) + ((1141 / 32000000 : ℝ) * (w 10 * w 11) + (1121 / 32000000 : ℝ) * (w 10 * w 12))) + ((1177 / 64000000 : ℝ) * (w 11 * w 11) + ((1157 / 32000000 : ℝ) * (w 11 * w 12) + (1201 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h23)) (mul_nonneg (by norm_num) (mul_nonneg h2 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h43)) (mul_nonneg (by norm_num) (mul_nonneg h2 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (mul_nonneg (by norm_num) (mul_nonneg h15 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (mul_nonneg (by norm_num) (mul_nonneg h15 h45)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (mul_nonneg (by norm_num) (mul_nonneg h17 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h30)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h42)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h41)) (mul_nonneg (by norm_num) (mul_nonneg h21 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (mul_nonneg (by norm_num) (mul_nonneg h22 h46))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (mul_nonneg (by norm_num) (mul_nonneg h23 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h45)) (mul_nonneg (by norm_num) (mul_nonneg h23 h46)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h25 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h31)) (mul_nonneg (by norm_num) (mul_nonneg h26 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h28)) (mul_nonneg (by norm_num) (mul_nonneg h27 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h44)) (mul_nonneg (by norm_num) (mul_nonneg h28 h28)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h38)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h31)) (mul_nonneg (by norm_num) (mul_nonneg h30 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h45)) (mul_nonneg (by norm_num) (mul_nonneg h32 h46))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h44)) (mul_nonneg (by norm_num) (mul_nonneg h37 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h41)) (mul_nonneg (by norm_num) (mul_nonneg h38 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h43)) (mul_nonneg (by norm_num) (mul_nonneg h41 h46)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h44 h44)) (mul_nonneg (by norm_num) (mul_nonneg h44 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h45 h46)) (add_nonneg square0 (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, take095_0, take095_1, take095_2, take095_3, take095_4, take095_5, take095_6, take095_7, take095_8, take095_9, take095_10, take095_11, take095_12, take095_13] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take095_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take095_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take095_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take095_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take095_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take095_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take095_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take095_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take095_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take095_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take095_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take095_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take095_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take095_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13]
#print axioms cell095
end E128Session82f0.QFull
