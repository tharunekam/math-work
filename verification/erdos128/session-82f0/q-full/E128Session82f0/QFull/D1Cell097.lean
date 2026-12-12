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

def take097_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take097_1 (w : W) : W := fun i => match i.val with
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

def take097_2 (w : W) : W := fun i => match i.val with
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

def take097_3 (w : W) : W := fun i => match i.val with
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

def take097_4 (w : W) : W := fun i => match i.val with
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

def take097_5 (w : W) : W := fun i => match i.val with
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

def take097_6 (w : W) : W := fun i => match i.val with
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

def take097_7 (w : W) : W := fun i => match i.val with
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

def take097_8 (w : W) : W := fun i => match i.val with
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

def take097_9 (w : W) : W := fun i => match i.val with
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

def take097_10 (w : W) : W := fun i => match i.val with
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

def take097_11 (w : W) : W := fun i => match i.val with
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

def take097_12 (w : W) : W := fun i => match i.val with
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
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | _ => w 12

def take097_13 (w : W) : W := fun i => match i.val with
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

def take097_14 (w : W) : W := fun i => match i.val with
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

def take097_15 (w : W) : W := fun i => match i.val with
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

def take097_16 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))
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
  | _ => w 12

theorem cell097 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h34 : 0 ≤ (-(cut0 w)))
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
    (h46 : 0 ≤ (-(cut99 w)))
    (h47 : 0 ≤ (-(cut100 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi0 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ ((-(cut99 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap0 : ∀ i, 0 ≤ take097_0 w i ∧ take097_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take097_0 w) = mass w / 2 := by
    norm_num [mass, take097_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap1 : ∀ i, 0 ≤ take097_1 w i ∧ take097_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take097_1 w) = mass w / 2 := by
    norm_num [mass, take097_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap2 : ∀ i, 0 ≤ take097_2 w i ∧ take097_2 w i ≤ w i := by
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
  have mass2 : mass (take097_2 w) = mass w / 2 := by
    norm_num [mass, take097_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap3 : ∀ i, 0 ≤ take097_3 w i ∧ take097_3 w i ≤ w i := by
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
  have mass3 : mass (take097_3 w) = mass w / 2 := by
    norm_num [mass, take097_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut98 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap4 : ∀ i, 0 ≤ take097_4 w i ∧ take097_4 w i ≤ w i := by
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
  have mass4 : mass (take097_4 w) = mass w / 2 := by
    norm_num [mass, take097_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi5 : 0 ≤ w 1 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f16 w))) + ((1 / 2 : ℝ) * (cut84 w) + ((1 / 2 : ℝ) * ((-(cut85 w))) + (1 / 2 : ℝ) * ((-(cut99 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap5 : ∀ i, 0 ≤ take097_5 w i ∧ take097_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
  have mass5 : mass (take097_5 w) = mass w / 2 := by
    norm_num [mass, take097_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap6 : ∀ i, 0 ≤ take097_6 w i ∧ take097_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass6 : mass (take097_6 w) = mass w / 2 := by
    norm_num [mass, take097_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi7 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap7 : ∀ i, 0 ≤ take097_7 w i ∧ take097_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take097_7 w) = mass w / 2 := by
    norm_num [mass, take097_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut93 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap8 : ∀ i, 0 ≤ take097_8 w i ∧ take097_8 w i ≤ w i := by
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
  have mass8 : mass (take097_8 w) = mass w / 2 := by
    norm_num [mass, take097_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut45 w)) + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi9 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut98 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap9 : ∀ i, 0 ≤ take097_9 w i ∧ take097_9 w i ≤ w i := by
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
  have mass9 : mass (take097_9 w) = mass w / 2 := by
    norm_num [mass, take097_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut100 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi10 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut98 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap10 : ∀ i, 0 ≤ take097_10 w i ∧ take097_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take097_10 w) = mass w / 2 := by
    norm_num [mass, take097_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi11 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut92 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap11 : ∀ i, 0 ≤ take097_11 w i ∧ take097_11 w i ≤ w i := by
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
  have mass11 : mass (take097_11 w) = mass w / 2 := by
    norm_num [mass, take097_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi12 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f10 w + (f19 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap12 : ∀ i, 0 ≤ take097_12 w i ∧ take097_12 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take097_12 w) = mass w / 2 := by
    norm_num [mass, take097_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi13 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap13 : ∀ i, 0 ≤ take097_13 w i ∧ take097_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass13 : mass (take097_13 w) = mass w / 2 := by
    norm_num [mass, take097_13] ; ring
  have lo14 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi14 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap14 : ∀ i, 0 ≤ take097_14 w i ∧ take097_14 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo14, sub_nonneg.mp hi14⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass14 : mass (take097_14 w) = mass w / 2 := by
    norm_num [mass, take097_14] ; ring
  have lo15 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((-(cut99 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi15 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap15 : ∀ i, 0 ≤ take097_15 w i ∧ take097_15 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo15, sub_nonneg.mp hi15⟩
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
  have mass15 : mass (take097_15 w) = mass w / 2 := by
    norm_num [mass, take097_15] ; ring
  have lo16 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut99 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have hi16 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (((3 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f5 w) + f10 w)) + (((1 / 2 : ℝ) * (f16 w) + (1 / 2 : ℝ) * (f19 w)) + ((1 / 2 : ℝ) * ((-(cut89 w))) + (1 / 2 : ℝ) * ((-(cut94 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100] ; ring
  have cap16 : ∀ i, 0 ≤ take097_16 w i ∧ take097_16 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo16, sub_nonneg.mp hi16⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass16 : mass (take097_16 w) = mass w / 2 := by
    norm_num [mass, take097_16] ; ring
  have square0 : 0 ≤ (2407 / 1250000 : ℝ) * (((((4 * (w 0) + w 2) + ((-2) * (w 3) + (w 4 + (-(w 5))))) + ((3 * (w 6) + ((-(w 7)) + w 9)) + ((-3) * (w 10) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (1247 / 2000000 : ℝ) * (((((5 * (w 0) + (4 * (w 1) + w 2)) + ((-2) * (w 3) + (3 * (w 4) + (-8) * (w 5)))) + ((3 * (w 6) + ((-(w 7)) + (-3) * (w 8))) + (((-2) * (w 9) + (-(w 10))) + ((-5) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (3 / 5000000 : ℝ) * (((((7 * (w 0) + ((-4) * (w 1) + 8 * (w 2))) + ((-3) * (w 3) + ((-(w 4)) + 3 * (w 6)))) + (((-4) * (w 7) + ((-6) * (w 8) + 2 * (w 9))) + ((-3) * (w 10) + (3 * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (807 / 2000000 : ℝ) * (((((4 * (w 0) + (2 * (w 1) + (-3) * (w 2))) + (w 3 + (5 * (w 4) + (-(w 5))))) + ((4 * (w 6) + ((-5) * (w 7) + (-3) * (w 8))) + ((w 9 + (-4) * (w 10)) + ((-8) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (1107 / 5000000 : ℝ) * (((((w 0 + ((-8) * (w 1) + 5 * (w 2))) + ((-(w 3)) + (w 4 + 3 * (w 5)))) + ((7 * (w 6) + (w 7 + 3 * (w 8))) + ((-3) * (w 9) + ((-4) * (w 10) + w 11))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (129 / 312500 : ℝ) * (((((6 * (w 0) + (w 1 + 3 * (w 2))) + ((-2) * (w 3) + ((-2) * (w 5) + 3 * (w 6)))) + (((-2) * (w 7) + ((-4) * (w 8) + w 9)) + ((-3) * (w 10) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (511 / 1000000 : ℝ) * (((((5 * (w 0) + w 2) + ((-4) * (w 3) + ((-8) * (w 5) + (-4) * (w 6)))) + ((8 * (w 8) + 5 * (w 9)) + (6 * (w 10) + ((-3) * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (361 / 500000 : ℝ) * (((((8 * (w 0) + 8 * (w 1)) + (3 * (w 2) + ((-4) * (w 5) + 2 * (w 6)))) + (((-4) * (w 7) + (-5) * (w 8)) + ((-8) * (w 10) + ((-6) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (1561 / 2000000 : ℝ) * (((((2 * (w 0) + (3 * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-4) * (w 4) + (-4) * (w 5)))) + (((-6) * (w 6) + ((-(w 7)) + 3 * (w 9))) + (4 * (w 10) + (3 * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (327 / 625000 : ℝ) * (((((8 * (w 0) + (4 * (w 1) + 6 * (w 2))) + ((-4) * (w 3) + ((-2) * (w 4) + (-8) * (w 5)))) + (((-(w 6)) + ((-3) * (w 7) + (-5) * (w 8))) + ((5 * (w 9) + 3 * (w 10)) + ((-3) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (6073 / 5000000 : ℝ) * (((((w 1 + ((-(w 2)) + (-(w 3)))) + ((-(w 4)) + ((-(w 5)) + (-3) * (w 6)))) + ((w 7 + (3 * (w 8) + 2 * (w 9))) + (w 10 + (3 * (w 11) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (851 / 10000000 : ℝ) * (((((6 * (w 0) + 6 * (w 2)) + ((-4) * (w 3) + ((-8) * (w 5) + 2 * (w 6)))) + ((w 7 + 5 * (w 8)) + ((-(w 9)) + (2 * (w 10) + (-3) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (5293 / 10000000 : ℝ) * (((((5 * (w 0) + 5 * (w 2)) + ((-3) * (w 3) + (-6) * (w 5))) + ((w 6 + 4 * (w 8)) + (w 10 + (-2) * (w 11))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (149 / 125000 : ℝ) * (((((2 * (w 0) + (8 * (w 1) + w 2)) + (4 * (w 3) + ((-2) * (w 4) + (-3) * (w 5)))) + (((-7) * (w 6) + ((-3) * (w 7) + (-5) * (w 8))) + (4 * (w 10) + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((((37123 / 5000000 : ℝ) * (energy (take097_0 w)) + (63171 / 10000000 : ℝ) * (energy (take097_1 w))) + ((29313 / 2500000 : ℝ) * (energy (take097_2 w)) + (425717 / 10000000 : ℝ) * (energy (take097_3 w)))) + (((108483 / 2000000 : ℝ) * (energy (take097_4 w)) + (847 / 312500 : ℝ) * (energy (take097_5 w))) + ((174871 / 2500000 : ℝ) * (energy (take097_6 w)) + (459649 / 2500000 : ℝ) * (energy (take097_7 w))))) + ((((621 / 25000 : ℝ) * (energy (take097_8 w)) + (412351 / 5000000 : ℝ) * (energy (take097_9 w))) + ((1491439 / 10000000 : ℝ) * (energy (take097_10 w)) + (6191 / 78125 : ℝ) * (energy (take097_11 w)))) + (((127057 / 10000000 : ℝ) * (energy (take097_12 w)) + (101543 / 10000000 : ℝ) * (energy (take097_13 w))) + ((227379 / 2500000 : ℝ) * (energy (take097_14 w)) + ((25897 / 1250000 : ℝ) * (energy (take097_15 w)) + (754867 / 5000000 : ℝ) * (energy (take097_16 w))))))) := by
    calc
      0 ≤ ((((((((475367 / 2500000 : ℝ) * ((w 0) * (f2 w)) + (335309 / 10000000 : ℝ) * ((w 2) * (f18 w))) + ((14551 / 1000000 : ℝ) * ((w 2) * (cut88 w)) + ((81881 / 5000000 : ℝ) * ((w 2) * ((-(cut91 w)))) + (363743 / 10000000 : ℝ) * ((f1 w) * (f2 w))))) + (((201447 / 1250000 : ℝ) * ((f1 w) * (f20 w)) + (250133 / 10000000 : ℝ) * ((f1 w) * ((-(cut45 w))))) + ((1573113 / 10000000 : ℝ) * ((f1 w) * ((-(cut91 w)))) + ((296491 / 10000000 : ℝ) * ((f1 w) * ((-(cut99 w)))) + (707371 / 10000000 : ℝ) * ((f2 w) * (f2 w)))))) + ((((76239 / 500000 : ℝ) * ((f2 w) * (f3 w)) + (171529 / 1250000 : ℝ) * ((f2 w) * (f4 w))) + ((1172123 / 5000000 : ℝ) * ((f2 w) * (f5 w)) + ((4865049 / 10000000 : ℝ) * ((f2 w) * (f10 w)) + (727581 / 10000000 : ℝ) * ((f2 w) * (f14 w))))) + (((234427 / 2000000 : ℝ) * ((f2 w) * (f16 w)) + (1476761 / 10000000 : ℝ) * ((f2 w) * (f20 w))) + ((702879 / 10000000 : ℝ) * ((f2 w) * (cut92 w)) + ((1062567 / 10000000 : ℝ) * ((f2 w) * ((-(cut94 w)))) + (162979 / 10000000 : ℝ) * ((f2 w) * (cut98 w))))))) + (((((163837 / 2500000 : ℝ) * ((f4 w) * (f13 w)) + (1820477 / 10000000 : ℝ) * ((f4 w) * (cut92 w))) + ((47791 / 10000000 : ℝ) * ((f5 w) * (f13 w)) + ((1350501 / 5000000 : ℝ) * ((f5 w) * (f20 w)) + (46979 / 10000000 : ℝ) * ((f5 w) * ((-(cut94 w))))))) + (((1122119 / 5000000 : ℝ) * ((f5 w) * ((-(cut99 w)))) + (378771 / 10000000 : ℝ) * ((f6 w) * (f16 w))) + ((938187 / 10000000 : ℝ) * ((f6 w) * (cut92 w)) + ((77591 / 2500000 : ℝ) * ((f6 w) * ((-(cut99 w)))) + (91363 / 5000000 : ℝ) * ((f7 w) * (f19 w)))))) + ((((404359 / 10000000 : ℝ) * ((f7 w) * (f20 w)) + (28021 / 5000000 : ℝ) * ((f7 w) * (cut84 w))) + ((169561 / 5000000 : ℝ) * ((f8 w) * (f14 w)) + ((421931 / 10000000 : ℝ) * ((f8 w) * (f18 w)) + (87079 / 500000 : ℝ) * ((f8 w) * (f20 w))))) + (((468817 / 5000000 : ℝ) * ((f8 w) * (cut88 w)) + ((290003 / 10000000 : ℝ) * ((f9 w) * (f20 w)) + (52277 / 625000 : ℝ) * ((f9 w) * (cut92 w)))) + ((108427 / 1250000 : ℝ) * ((f10 w) * (f10 w)) + ((2483329 / 10000000 : ℝ) * ((f10 w) * (f14 w)) + (967783 / 10000000 : ℝ) * ((f10 w) * (f20 w)))))))) + ((((((5329 / 125000 : ℝ) * ((f10 w) * (cut88 w)) + (259291 / 2500000 : ℝ) * ((f14 w) * ((-(cut94 w))))) + ((176767 / 1250000 : ℝ) * ((f17 w) * (f19 w)) + ((346567 / 5000000 : ℝ) * ((f18 w) * (cut92 w)) + (188841 / 5000000 : ℝ) * ((f18 w) * ((-(cut94 w))))))) + (((4529 / 80000 : ℝ) * ((f19 w) * ((-(cut45 w)))) + (5887 / 2500000 : ℝ) * ((f19 w) * ((-(cut85 w))))) + ((1102977 / 10000000 : ℝ) * ((f19 w) * (cut92 w)) + ((6509 / 312500 : ℝ) * ((f19 w) * ((-(cut99 w)))) + (6503 / 156250 : ℝ) * ((f20 w) * ((-(cut93 w)))))))) + ((((3027 / 50000 : ℝ) * (((-(cut45 w))) * (cut84 w)) + (131751 / 10000000 : ℝ) * (((-(cut45 w))) * (cut92 w))) + ((902487 / 10000000 : ℝ) * (((-(cut45 w))) * ((-(cut94 w)))) + ((182769 / 2000000 : ℝ) * (((-(cut85 w))) * (cut92 w)) + (6199 / 1250000 : ℝ) * (((-(cut89 w))) * (cut92 w))))) + (((136083 / 10000000 : ℝ) * ((cut92 w) * ((-(cut99 w)))) + (67609 / 5000000 : ℝ) * (((-(cut93 w))) * ((-(cut99 w))))) + ((1962841 / 10000000 : ℝ) * (((-(cut94 w))) * ((-(cut100 w)))) + ((2407 / 1250000 : ℝ) * (((((4 * (w 0) + w 2) + ((-2) * (w 3) + (w 4 + (-(w 5))))) + ((3 * (w 6) + ((-(w 7)) + w 9)) + ((-3) * (w 10) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) + (1247 / 2000000 : ℝ) * (((((5 * (w 0) + (4 * (w 1) + w 2)) + ((-2) * (w 3) + (3 * (w 4) + (-8) * (w 5)))) + ((3 * (w 6) + ((-(w 7)) + (-3) * (w 8))) + (((-2) * (w 9) + (-(w 10))) + ((-5) * (w 11) + 3 * (w 12)))))) ^ 2)))))) + (((((3 / 5000000 : ℝ) * (((((7 * (w 0) + ((-4) * (w 1) + 8 * (w 2))) + ((-3) * (w 3) + ((-(w 4)) + 3 * (w 6)))) + (((-4) * (w 7) + ((-6) * (w 8) + 2 * (w 9))) + ((-3) * (w 10) + (3 * (w 11) + 4 * (w 12)))))) ^ 2) + (807 / 2000000 : ℝ) * (((((4 * (w 0) + (2 * (w 1) + (-3) * (w 2))) + (w 3 + (5 * (w 4) + (-(w 5))))) + ((4 * (w 6) + ((-5) * (w 7) + (-3) * (w 8))) + ((w 9 + (-4) * (w 10)) + ((-8) * (w 11) + 6 * (w 12)))))) ^ 2)) + ((1107 / 5000000 : ℝ) * (((((w 0 + ((-8) * (w 1) + 5 * (w 2))) + ((-(w 3)) + (w 4 + 3 * (w 5)))) + ((7 * (w 6) + (w 7 + 3 * (w 8))) + ((-3) * (w 9) + ((-4) * (w 10) + w 11))))) ^ 2) + ((129 / 312500 : ℝ) * (((((6 * (w 0) + (w 1 + 3 * (w 2))) + ((-2) * (w 3) + ((-2) * (w 5) + 3 * (w 6)))) + (((-2) * (w 7) + ((-4) * (w 8) + w 9)) + ((-3) * (w 10) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) + (511 / 1000000 : ℝ) * (((((5 * (w 0) + w 2) + ((-4) * (w 3) + ((-8) * (w 5) + (-4) * (w 6)))) + ((8 * (w 8) + 5 * (w 9)) + (6 * (w 10) + ((-3) * (w 11) + (-(w 12))))))) ^ 2)))) + (((361 / 500000 : ℝ) * (((((8 * (w 0) + 8 * (w 1)) + (3 * (w 2) + ((-4) * (w 5) + 2 * (w 6)))) + (((-4) * (w 7) + (-5) * (w 8)) + ((-8) * (w 10) + ((-6) * (w 11) + 4 * (w 12)))))) ^ 2) + (1561 / 2000000 : ℝ) * (((((2 * (w 0) + (3 * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-4) * (w 4) + (-4) * (w 5)))) + (((-6) * (w 6) + ((-(w 7)) + 3 * (w 9))) + (4 * (w 10) + (3 * (w 11) + (-(w 12))))))) ^ 2)) + ((327 / 625000 : ℝ) * (((((8 * (w 0) + (4 * (w 1) + 6 * (w 2))) + ((-4) * (w 3) + ((-2) * (w 4) + (-8) * (w 5)))) + (((-(w 6)) + ((-3) * (w 7) + (-5) * (w 8))) + ((5 * (w 9) + 3 * (w 10)) + ((-3) * (w 11) + 4 * (w 12)))))) ^ 2) + ((6073 / 5000000 : ℝ) * (((((w 1 + ((-(w 2)) + (-(w 3)))) + ((-(w 4)) + ((-(w 5)) + (-3) * (w 6)))) + ((w 7 + (3 * (w 8) + 2 * (w 9))) + (w 10 + (3 * (w 11) + (-4) * (w 12)))))) ^ 2) + (851 / 10000000 : ℝ) * (((((6 * (w 0) + 6 * (w 2)) + ((-4) * (w 3) + ((-8) * (w 5) + 2 * (w 6)))) + ((w 7 + 5 * (w 8)) + ((-(w 9)) + (2 * (w 10) + (-3) * (w 11)))))) ^ 2))))) + ((((5293 / 10000000 : ℝ) * (((((5 * (w 0) + 5 * (w 2)) + ((-3) * (w 3) + (-6) * (w 5))) + ((w 6 + 4 * (w 8)) + (w 10 + (-2) * (w 11))))) ^ 2) + (149 / 125000 : ℝ) * (((((2 * (w 0) + (8 * (w 1) + w 2)) + (4 * (w 3) + ((-2) * (w 4) + (-3) * (w 5)))) + (((-7) * (w 6) + ((-3) * (w 7) + (-5) * (w 8))) + (4 * (w 10) + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2)) + ((733 / 128000000 : ℝ) * (w 0 * w 0) + ((677 / 64000000 : ℝ) * (w 0 * w 1) + (42046881 / 320000000 : ℝ) * (w 0 * w 2)))) + (((2241 / 320000000 : ℝ) * (w 0 * w 3) + ((1433 / 320000000 : ℝ) * (w 0 * w 4) + (429 / 64000000 : ℝ) * (w 0 * w 5))) + ((1469 / 320000000 : ℝ) * (w 0 * w 6) + ((1897 / 320000000 : ℝ) * (w 0 * w 7) + (857 / 320000000 : ℝ) * (w 0 * w 8)))))))) + (((((((3993 / 320000000 : ℝ) * (w 0 * w 9) + (3161 / 320000000 : ℝ) * (w 0 * w 10)) + ((3261 / 320000000 : ℝ) * (w 0 * w 11) + ((2897 / 320000000 : ℝ) * (w 0 * w 12) + (2209 / 640000000 : ℝ) * (w 1 * w 1)))) + (((4073 / 320000000 : ℝ) * (w 1 * w 2) + (2377 / 320000000 : ℝ) * (w 1 * w 3)) + ((2049 / 320000000 : ℝ) * (w 1 * w 4) + ((2441 / 320000000 : ℝ) * (w 1 * w 5) + (577 / 64000000 : ℝ) * (w 1 * w 6))))) + ((((2481 / 320000000 : ℝ) * (w 1 * w 7) + (2689 / 320000000 : ℝ) * (w 1 * w 8)) + ((2561 / 320000000 : ℝ) * (w 1 * w 9) + ((2401 / 320000000 : ℝ) * (w 1 * w 10) + (109 / 12800000 : ℝ) * (w 1 * w 11)))) + (((2681 / 320000000 : ℝ) * (w 1 * w 12) + (2289 / 640000000 : ℝ) * (w 2 * w 2)) + ((2609 / 320000000 : ℝ) * (w 2 * w 3) + ((2409 / 320000000 : ℝ) * (w 2 * w 4) + (89 / 12800000 : ℝ) * (w 2 * w 5)))))) + (((((1837 / 320000000 : ℝ) * (w 2 * w 6) + (261 / 64000000 : ℝ) * (w 2 * w 7)) + ((137 / 320000000 : ℝ) * (w 2 * w 8) + ((3913 / 320000000 : ℝ) * (w 2 * w 9) + (533 / 64000000 : ℝ) * (w 2 * w 10)))) + (((2061 / 320000000 : ℝ) * (w 2 * w 11) + (3777 / 320000000 : ℝ) * (w 2 * w 12)) + ((2801 / 640000000 : ℝ) * (w 3 * w 3) + ((2793 / 320000000 : ℝ) * (w 3 * w 4) + (2737 / 320000000 : ℝ) * (w 3 * w 5))))) + ((((2957 / 320000000 : ℝ) * (w 3 * w 6) + (3001 / 320000000 : ℝ) * (w 3 * w 7)) + ((661 / 64000000 : ℝ) * (w 3 * w 8) + ((341 / 64000000 : ℝ) * (w 3 * w 9) + (469 / 64000000 : ℝ) * (w 3 * w 10)))) + (((2509 / 320000000 : ℝ) * (w 3 * w 11) + ((461 / 64000000 : ℝ) * (w 3 * w 12) + (2209 / 640000000 : ℝ) * (w 4 * w 4))) + ((3433 / 320000000 : ℝ) * (w 4 * w 5) + ((2181 / 320000000 : ℝ) * (w 4 * w 6) + (3377 / 320000000 : ℝ) * (w 4 * w 7))))))) + ((((((3169 / 320000000 : ℝ) * (w 4 * w 8) + (2273 / 320000000 : ℝ) * (w 4 * w 9)) + ((2881 / 320000000 : ℝ) * (w 4 * w 10) + ((3653 / 320000000 : ℝ) * (w 4 * w 11) + (1657 / 320000000 : ℝ) * (w 4 * w 12)))) + (((2353 / 640000000 : ℝ) * (w 5 * w 5) + (3501 / 320000000 : ℝ) * (w 5 * w 6)) + ((3161 / 320000000 : ℝ) * (w 5 * w 7) + ((3433 / 320000000 : ℝ) * (w 5 * w 8) + (1193 / 320000000 : ℝ) * (w 5 * w 9))))) + ((((2057 / 320000000 : ℝ) * (w 5 * w 10) + (2093 / 320000000 : ℝ) * (w 5 * w 11)) + ((2337 / 320000000 : ℝ) * (w 5 * w 12) + ((81 / 25600000 : ℝ) * (w 6 * w 6) + (2901 / 320000000 : ℝ) * (w 6 * w 7)))) + (((1797 / 320000000 : ℝ) * (w 6 * w 8) + (2597 / 320000000 : ℝ) * (w 6 * w 9)) + ((2661 / 320000000 : ℝ) * (w 6 * w 10) + ((3497 / 320000000 : ℝ) * (w 6 * w 11) + (2109 / 320000000 : ℝ) * (w 6 * w 12)))))) + (((((2561 / 640000000 : ℝ) * (w 7 * w 7) + (2929 / 320000000 : ℝ) * (w 7 * w 8)) + ((2353 / 320000000 : ℝ) * (w 7 * w 9) + ((2257 / 320000000 : ℝ) * (w 7 * w 10) + (401 / 64000000 : ℝ) * (w 7 * w 11)))) + (((2697 / 320000000 : ℝ) * (w 7 * w 12) + (3617 / 640000000 : ℝ) * (w 8 * w 8)) + ((2689 / 320000000 : ℝ) * (w 8 * w 9) + ((2977 / 320000000 : ℝ) * (w 8 * w 10) + (513 / 64000000 : ℝ) * (w 8 * w 11))))) + ((((1913 / 320000000 : ℝ) * (w 8 * w 12) + (3169 / 640000000 : ℝ) * (w 9 * w 9)) + ((621 / 64000000 : ℝ) * (w 9 * w 10) + ((2437 / 320000000 : ℝ) * (w 9 * w 11) + (2841 / 320000000 : ℝ) * (w 9 * w 12)))) + (((2977 / 640000000 : ℝ) * (w 10 * w 10) + ((1861 / 320000000 : ℝ) * (w 10 * w 11) + (3033 / 320000000 : ℝ) * (w 10 * w 12))) + ((1321 / 640000000 : ℝ) * (w 11 * w 11) + ((3421 / 320000000 : ℝ) * (w 11 * w 12) + (477 / 128000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h2 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h41)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h46)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (mul_nonneg (by norm_num) (mul_nonneg h15 h45))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h26)) (mul_nonneg (by norm_num) (mul_nonneg h17 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h46)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h46)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h27 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h42)) (mul_nonneg (by norm_num) (mul_nonneg h31 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h46)) (mul_nonneg (by norm_num) (mul_nonneg h33 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (mul_nonneg (by norm_num) (mul_nonneg h35 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h42)) (mul_nonneg (by norm_num) (mul_nonneg h40 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h46)) (mul_nonneg (by norm_num) (mul_nonneg h43 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h44 h47)) (add_nonneg square0 square1))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg square2 square3) (add_nonneg square4 (add_nonneg square5 square6))) (add_nonneg (add_nonneg square7 square8) (add_nonneg square9 (add_nonneg square10 square11)))) (add_nonneg (add_nonneg (add_nonneg square12 square13) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, cut99, cut100, take097_0, take097_1, take097_2, take097_3, take097_4, take097_5, take097_6, take097_7, take097_8, take097_9, take097_10, take097_11, take097_12, take097_13, take097_14, take097_15, take097_16] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take097_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take097_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take097_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take097_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take097_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take097_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take097_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take097_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take097_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take097_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take097_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take097_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take097_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take097_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  have bad14 : (mass w)^2 / 25 < energy (take097_14 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap14, mass14, h⟩)
  have bad15 : (mass w)^2 / 25 < energy (take097_15 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap15, mass15, h⟩)
  have bad16 : (mass w)^2 / 25 < energy (take097_16 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap16, mass16, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14, bad15, bad16]
#print axioms cell097
end E128Session82f0.QFull
