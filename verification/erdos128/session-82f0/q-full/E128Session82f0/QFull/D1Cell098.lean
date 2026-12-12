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

def take098_0 (w : W) : W := fun i => match i.val with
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

def take098_1 (w : W) : W := fun i => match i.val with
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

def take098_2 (w : W) : W := fun i => match i.val with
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

def take098_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take098_4 (w : W) : W := fun i => match i.val with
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

def take098_5 (w : W) : W := fun i => match i.val with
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

def take098_6 (w : W) : W := fun i => match i.val with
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

def take098_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take098_8 (w : W) : W := fun i => match i.val with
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

def take098_9 (w : W) : W := fun i => match i.val with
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

def take098_10 (w : W) : W := fun i => match i.val with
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

theorem cell098 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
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
    (_h29 : 0 ≤ f16 w)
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
    (h45 : 0 ≤ (-(cut98 w))) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap0 : ∀ i, 0 ≤ take098_0 w i ∧ take098_0 w i ≤ w i := by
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
  have mass0 : mass (take098_0 w) = mass w / 2 := by
    norm_num [mass, take098_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap1 : ∀ i, 0 ≤ take098_1 w i ∧ take098_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take098_1 w) = mass w / 2 := by
    norm_num [mass, take098_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap2 : ∀ i, 0 ≤ take098_2 w i ∧ take098_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take098_2 w) = mass w / 2 := by
    norm_num [mass, take098_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut98 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap3 : ∀ i, 0 ≤ take098_3 w i ∧ take098_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take098_3 w) = mass w / 2 := by
    norm_num [mass, take098_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap4 : ∀ i, 0 ≤ take098_4 w i ∧ take098_4 w i ≤ w i := by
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
  have mass4 : mass (take098_4 w) = mass w / 2 := by
    norm_num [mass, take098_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap5 : ∀ i, 0 ≤ take098_5 w i ∧ take098_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take098_5 w) = mass w / 2 := by
    norm_num [mass, take098_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap6 : ∀ i, 0 ≤ take098_6 w i ∧ take098_6 w i ≤ w i := by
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
  have mass6 : mass (take098_6 w) = mass w / 2 := by
    norm_num [mass, take098_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut98 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap7 : ∀ i, 0 ≤ take098_7 w i ∧ take098_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take098_7 w) = mass w / 2 := by
    norm_num [mass, take098_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut94 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi8 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut92 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap8 : ∀ i, 0 ≤ take098_8 w i ∧ take098_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take098_8 w) = mass w / 2 := by
    norm_num [mass, take098_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi9 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap9 : ∀ i, 0 ≤ take098_9 w i ∧ take098_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take098_9 w) = mass w / 2 := by
    norm_num [mass, take098_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have hi10 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98] ; ring
  have cap10 : ∀ i, 0 ≤ take098_10 w i ∧ take098_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take098_10 w) = mass w / 2 := by
    norm_num [mass, take098_10] ; ring
  have square0 : 0 ≤ (2017 / 2500000 : ℝ) * (((((2 * (w 0) + (3 * (w 1) + (-3) * (w 2))) + (3 * (w 4) + (w 5 + w 6))) + (((-3) * (w 7) + ((-2) * (w 8) + 4 * (w 9))) + ((-2) * (w 10) + ((-4) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (521 / 10000000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + w 2)) + ((-2) * (w 3) + (2 * (w 4) + (-(w 5))))) + ((2 * (w 6) + (2 * (w 7) + (-(w 8)))) + ((-2) * (w 9) + ((-2) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (2429 / 5000000 : ℝ) * (((((8 * (w 0) + ((-3) * (w 1) + 2 * (w 2))) + ((-4) * (w 3) + (4 * (w 4) + (-2) * (w 5)))) + ((4 * (w 6) + (4 * (w 7) + (-2) * (w 8))) + (((-4) * (w 9) + (-(w 10))) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (967 / 1000000 : ℝ) * (((((4 * (w 0) + (4 * (w 1) + (-2) * (w 2))) + ((-(w 4)) + ((-(w 5)) + (-(w 6))))) + (((-4) * (w 7) + ((-7) * (w 8) + 8 * (w 9))) + (5 * (w 10) + ((-5) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (1963 / 10000000 : ℝ) * (((((5 * (w 0) + (-(w 1))) + (4 * (w 2) + ((-2) * (w 3) + w 4))) + (((-6) * (w 5) + (w 8 + (-(w 9)))) + (5 * (w 10) + ((-5) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (4917 / 10000000 : ℝ) * (((((w 0 + ((-(w 1)) + 8 * (w 2))) + (w 3 + ((-(w 4)) + 5 * (w 5)))) + ((2 * (w 6) + (2 * (w 7) + (-4) * (w 8))) + (((-7) * (w 9) + 2 * (w 10)) + ((-5) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (12179 / 10000000 : ℝ) * (((((3 * (w 2) + 2 * (w 5)) + (w 6 + w 7)) + (((-(w 8)) + (-3) * (w 9)) + (w 10 + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (13367 / 10000000 : ℝ) * (((((4 * (w 2) + w 3) + (2 * (w 5) + (w 6 + w 7))) + (((-2) * (w 8) + (-4) * (w 9)) + (w 10 + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (4521 / 500000 : ℝ) * (((((3 * (w 0) + (3 * (w 1) + (-(w 2)))) + (w 3 + (w 4 + (-(w 5))))) + (((-(w 6)) + ((-(w 7)) + (-2) * (w 8))) + ((-(w 10)) + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (6621 / 1250000 : ℝ) * (((((4 * (w 0) + w 2) + (w 4 + 2 * (w 6))) + (((-(w 7)) + (-2) * (w 8)) + ((-4) * (w 11) + 3 * (w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (5347 / 2000000 : ℝ) * (((((w 0 + 3 * (w 1)) + ((-2) * (w 4) + ((-(w 5)) + (-2) * (w 6)))) + (((-2) * (w 7) + (2 * (w 8) + 3 * (w 9))) + ((-(w 10)) + ((-(w 11)) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (2839 / 10000000 : ℝ) * (((((4 * (w 0) + ((-6) * (w 1) + (-2) * (w 2))) + ((-3) * (w 3) + (2 * (w 4) + (-4) * (w 5)))) + ((3 * (w 6) + (5 * (w 7) + 8 * (w 8))) + ((-2) * (w 9) + ((-3) * (w 10) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (2327 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + 2 * (w 2))) + (w 3 + ((-(w 4)) + w 5))) + ((w 6 + (4 * (w 7) + (-3) * (w 8))) + (((-4) * (w 9) + 6 * (w 10)) + (w 11 + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (10511 / 10000000 : ℝ) * (((((5 * (w 0) + 2 * (w 1)) + (2 * (w 2) + (w 3 + (-(w 4))))) + (((-2) * (w 5) + ((-(w 6)) + w 8)) + ((-(w 9)) + ((-6) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((42287 / 2000000 : ℝ) * (energy (take098_0 w)) + (14 / 625 : ℝ) * (energy (take098_1 w))) + ((71629 / 2500000 : ℝ) * (energy (take098_2 w)) + ((388569 / 5000000 : ℝ) * (energy (take098_3 w)) + (2077859 / 10000000 : ℝ) * (energy (take098_4 w))))) + (((1149 / 12500 : ℝ) * (energy (take098_5 w)) + ((358023 / 2000000 : ℝ) * (energy (take098_6 w)) + (714393 / 5000000 : ℝ) * (energy (take098_7 w)))) + ((112077 / 1250000 : ℝ) * (energy (take098_8 w)) + ((97689 / 1000000 : ℝ) * (energy (take098_9 w)) + (82289 / 2000000 : ℝ) * (energy (take098_10 w)))))) := by
    calc
      0 ≤ ((((((((340539 / 10000000 : ℝ) * ((w 0) * (f10 w)) + (2341579 / 10000000 : ℝ) * ((w 3) * (f8 w))) + ((10493 / 5000000 : ℝ) * ((w 5) * ((-(cut85 w)))) + ((80227 / 625000 : ℝ) * ((w 6) * (f2 w)) + (998909 / 2000000 : ℝ) * ((w 8) * (f2 w))))) + (((11941 / 10000000 : ℝ) * ((w 10) * (f5 w)) + (134647 / 5000000 : ℝ) * ((w 10) * ((-(cut98 w))))) + ((226099 / 2500000 : ℝ) * ((f1 w) * (f2 w)) + ((244167 / 10000000 : ℝ) * ((f1 w) * (f20 w)) + (773621 / 5000000 : ℝ) * ((f1 w) * ((-(cut91 w)))))))) + ((((968547 / 2500000 : ℝ) * ((f2 w) * (f3 w)) + (221517 / 1000000 : ℝ) * ((f2 w) * (f5 w))) + ((635499 / 10000000 : ℝ) * ((f2 w) * (f7 w)) + ((1351659 / 10000000 : ℝ) * ((f2 w) * (f9 w)) + (865471 / 5000000 : ℝ) * ((f2 w) * (f10 w))))) + (((2627 / 12500 : ℝ) * ((f2 w) * (f19 w)) + ((31621 / 2000000 : ℝ) * ((f2 w) * (cut84 w)) + (229793 / 5000000 : ℝ) * ((f2 w) * (cut88 w)))) + ((78947 / 5000000 : ℝ) * ((f2 w) * (cut92 w)) + ((286021 / 10000000 : ℝ) * ((f2 w) * ((-(cut98 w)))) + (1572707 / 10000000 : ℝ) * ((f3 w) * (f19 w))))))) + (((((961 / 10000000 : ℝ) * ((f5 w) * (f15 w)) + (2251347 / 10000000 : ℝ) * ((f5 w) * (f19 w))) + ((3599 / 50000 : ℝ) * ((f5 w) * (f20 w)) + ((917291 / 10000000 : ℝ) * ((f5 w) * (cut84 w)) + (699787 / 10000000 : ℝ) * ((f6 w) * (f18 w))))) + (((73857 / 2500000 : ℝ) * ((f6 w) * ((-(cut98 w)))) + (2966259 / 10000000 : ℝ) * ((f7 w) * (f19 w))) + ((83787 / 10000000 : ℝ) * ((f8 w) * (f14 w)) + ((677249 / 10000000 : ℝ) * ((f8 w) * (f19 w)) + (87427 / 5000000 : ℝ) * ((f8 w) * (f20 w)))))) + ((((67363 / 2500000 : ℝ) * ((f8 w) * ((-(cut45 w)))) + (108963 / 5000000 : ℝ) * ((f8 w) * (cut88 w))) + ((616957 / 10000000 : ℝ) * ((f9 w) * (f20 w)) + ((39011 / 10000000 : ℝ) * ((f9 w) * (cut88 w)) + (64443 / 2500000 : ℝ) * ((f9 w) * ((-(cut89 w))))))) + (((8291 / 200000 : ℝ) * ((f9 w) * (cut92 w)) + ((322229 / 1000000 : ℝ) * ((f9 w) * ((-(cut98 w)))) + (68389 / 10000000 : ℝ) * ((f10 w) * (f14 w)))) + ((961477 / 10000000 : ℝ) * ((f10 w) * (f19 w)) + ((82229 / 5000000 : ℝ) * ((f10 w) * (f20 w)) + (2562269 / 10000000 : ℝ) * ((f10 w) * (cut88 w)))))))) + ((((((725231 / 10000000 : ℝ) * ((f12 w) * ((-(cut94 w)))) + (2727 / 80000 : ℝ) * ((f13 w) * ((-(cut0 w))))) + ((180009 / 10000000 : ℝ) * ((f13 w) * ((-(cut85 w)))) + ((444801 / 10000000 : ℝ) * ((f14 w) * ((-(cut94 w)))) + (261367 / 10000000 : ℝ) * ((f15 w) * ((-(cut85 w))))))) + (((746211 / 10000000 : ℝ) * ((f17 w) * (cut88 w)) + (32163 / 10000000 : ℝ) * ((f18 w) * (cut84 w))) + ((84953 / 1250000 : ℝ) * ((f18 w) * ((-(cut94 w)))) + ((725481 / 10000000 : ℝ) * ((f18 w) * ((-(cut98 w)))) + (10377 / 78125 : ℝ) * ((f19 w) * ((-(cut0 w)))))))) + ((((44949 / 1000000 : ℝ) * ((f19 w) * ((-(cut85 w)))) + (942527 / 5000000 : ℝ) * ((f19 w) * ((-(cut93 w))))) + ((8659 / 1250000 : ℝ) * ((f19 w) * ((-(cut98 w)))) + ((328963 / 10000000 : ℝ) * ((f20 w) * ((-(cut89 w)))) + (208997 / 5000000 : ℝ) * ((f20 w) * ((-(cut98 w))))))) + (((17553 / 400000 : ℝ) * (((-(cut0 w))) * (cut92 w)) + ((302293 / 10000000 : ℝ) * (((-(cut45 w))) * ((-(cut94 w)))) + (315457 / 5000000 : ℝ) * (((-(cut45 w))) * ((-(cut98 w)))))) + ((435669 / 5000000 : ℝ) * (((-(cut85 w))) * (cut92 w)) + ((650623 / 10000000 : ℝ) * ((cut88 w) * ((-(cut94 w)))) + (51653 / 1000000 : ℝ) * ((cut88 w) * ((-(cut98 w))))))))) + (((((20599 / 2500000 : ℝ) * (((-(cut89 w))) * ((-(cut91 w)))) + (681349 / 10000000 : ℝ) * (((-(cut93 w))) * ((-(cut98 w))))) + ((50819 / 2500000 : ℝ) * (((-(cut94 w))) * ((-(cut94 w)))) + ((2017 / 2500000 : ℝ) * (((((2 * (w 0) + (3 * (w 1) + (-3) * (w 2))) + (3 * (w 4) + (w 5 + w 6))) + (((-3) * (w 7) + ((-2) * (w 8) + 4 * (w 9))) + ((-2) * (w 10) + ((-4) * (w 11) + w 12))))) ^ 2) + (521 / 10000000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + w 2)) + ((-2) * (w 3) + (2 * (w 4) + (-(w 5))))) + ((2 * (w 6) + (2 * (w 7) + (-(w 8)))) + ((-2) * (w 9) + ((-2) * (w 11) + w 12))))) ^ 2)))) + (((2429 / 5000000 : ℝ) * (((((8 * (w 0) + ((-3) * (w 1) + 2 * (w 2))) + ((-4) * (w 3) + (4 * (w 4) + (-2) * (w 5)))) + ((4 * (w 6) + (4 * (w 7) + (-2) * (w 8))) + (((-4) * (w 9) + (-(w 10))) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) + ((967 / 1000000 : ℝ) * (((((4 * (w 0) + (4 * (w 1) + (-2) * (w 2))) + ((-(w 4)) + ((-(w 5)) + (-(w 6))))) + (((-4) * (w 7) + ((-7) * (w 8) + 8 * (w 9))) + (5 * (w 10) + ((-5) * (w 11) + 4 * (w 12)))))) ^ 2) + (1963 / 10000000 : ℝ) * (((((5 * (w 0) + (-(w 1))) + (4 * (w 2) + ((-2) * (w 3) + w 4))) + (((-6) * (w 5) + (w 8 + (-(w 9)))) + (5 * (w 10) + ((-5) * (w 11) + 4 * (w 12)))))) ^ 2))) + ((4917 / 10000000 : ℝ) * (((((w 0 + ((-(w 1)) + 8 * (w 2))) + (w 3 + ((-(w 4)) + 5 * (w 5)))) + ((2 * (w 6) + (2 * (w 7) + (-4) * (w 8))) + (((-7) * (w 9) + 2 * (w 10)) + ((-5) * (w 11) + 6 * (w 12)))))) ^ 2) + ((12179 / 10000000 : ℝ) * (((((3 * (w 2) + 2 * (w 5)) + (w 6 + w 7)) + (((-(w 8)) + (-3) * (w 9)) + (w 10 + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) + (13367 / 10000000 : ℝ) * (((((4 * (w 2) + w 3) + (2 * (w 5) + (w 6 + w 7))) + (((-2) * (w 8) + (-4) * (w 9)) + (w 10 + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2))))) + ((((4521 / 500000 : ℝ) * (((((3 * (w 0) + (3 * (w 1) + (-(w 2)))) + (w 3 + (w 4 + (-(w 5))))) + (((-(w 6)) + ((-(w 7)) + (-2) * (w 8))) + ((-(w 10)) + ((-(w 11)) + w 12))))) ^ 2) + (6621 / 1250000 : ℝ) * (((((4 * (w 0) + w 2) + (w 4 + 2 * (w 6))) + (((-(w 7)) + (-2) * (w 8)) + ((-4) * (w 11) + 3 * (w 12))))) ^ 2)) + ((5347 / 2000000 : ℝ) * (((((w 0 + 3 * (w 1)) + ((-2) * (w 4) + ((-(w 5)) + (-2) * (w 6)))) + (((-2) * (w 7) + (2 * (w 8) + 3 * (w 9))) + ((-(w 10)) + ((-(w 11)) + (-(w 12))))))) ^ 2) + ((2839 / 10000000 : ℝ) * (((((4 * (w 0) + ((-6) * (w 1) + (-2) * (w 2))) + ((-3) * (w 3) + (2 * (w 4) + (-4) * (w 5)))) + ((3 * (w 6) + (5 * (w 7) + 8 * (w 8))) + ((-2) * (w 9) + ((-3) * (w 10) + (-4) * (w 12)))))) ^ 2) + (2327 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + 2 * (w 2))) + (w 3 + ((-(w 4)) + w 5))) + ((w 6 + (4 * (w 7) + (-3) * (w 8))) + (((-4) * (w 9) + 6 * (w 10)) + (w 11 + 2 * (w 12)))))) ^ 2)))) + (((10511 / 10000000 : ℝ) * (((((5 * (w 0) + 2 * (w 1)) + (2 * (w 2) + (w 3 + (-(w 4))))) + (((-2) * (w 5) + ((-(w 6)) + w 8)) + ((-(w 9)) + ((-6) * (w 11) + 4 * (w 12)))))) ^ 2) + ((11891 / 640000000 : ℝ) * (w 0 * w 0) + (11399 / 320000000 : ℝ) * (w 0 * w 1))) + ((12463 / 320000000 : ℝ) * (w 0 * w 2) + ((2219 / 64000000 : ℝ) * (w 0 * w 3) + (11259 / 320000000 : ℝ) * (w 0 * w 4)))))))) + (((((((10587 / 320000000 : ℝ) * (w 0 * w 5) + (10979 / 320000000 : ℝ) * (w 0 * w 6)) + ((11407 / 320000000 : ℝ) * (w 0 * w 7) + ((10959 / 320000000 : ℝ) * (w 0 * w 8) + (2119 / 64000000 : ℝ) * (w 0 * w 9)))) + (((12139 / 320000000 : ℝ) * (w 0 * w 10) + (10443 / 320000000 : ℝ) * (w 0 * w 11)) + ((12303 / 320000000 : ℝ) * (w 0 * w 12) + ((10843 / 640000000 : ℝ) * (w 1 * w 1) + (10691 / 320000000 : ℝ) * (w 1 * w 2))))) + ((((10923 / 320000000 : ℝ) * (w 1 * w 3) + (11471 / 320000000 : ℝ) * (w 1 * w 4)) + ((2147 / 64000000 : ℝ) * (w 1 * w 5) + ((11479 / 320000000 : ℝ) * (w 1 * w 6) + (2311 / 64000000 : ℝ) * (w 1 * w 7)))) + (((12963 / 320000000 : ℝ) * (w 1 * w 8) + ((11287 / 320000000 : ℝ) * (w 1 * w 9) + (2003 / 64000000 : ℝ) * (w 1 * w 10))) + ((11391 / 320000000 : ℝ) * (w 1 * w 11) + ((411 / 12800000 : ℝ) * (w 1 * w 12) + (12843 / 640000000 : ℝ) * (w 2 * w 2)))))) + (((((11059 / 320000000 : ℝ) * (w 2 * w 3) + (2251 / 64000000 : ℝ) * (w 2 * w 4)) + ((10967 / 320000000 : ℝ) * (w 2 * w 5) + ((11647 / 320000000 : ℝ) * (w 2 * w 6) + (11947 / 320000000 : ℝ) * (w 2 * w 7)))) + (((11019 / 320000000 : ℝ) * (w 2 * w 8) + ((9951 / 320000000 : ℝ) * (w 2 * w 9) + (12263 / 320000000 : ℝ) * (w 2 * w 10))) + ((1979 / 64000000 : ℝ) * (w 2 * w 11) + ((12619 / 320000000 : ℝ) * (w 2 * w 12) + (11323 / 640000000 : ℝ) * (w 3 * w 3))))) + ((((11167 / 320000000 : ℝ) * (w 3 * w 4) + (11519 / 320000000 : ℝ) * (w 3 * w 5)) + ((11431 / 320000000 : ℝ) * (w 3 * w 6) + ((11603 / 320000000 : ℝ) * (w 3 * w 7) + (11699 / 320000000 : ℝ) * (w 3 * w 8)))) + (((11047 / 320000000 : ℝ) * (w 3 * w 9) + ((10927 / 320000000 : ℝ) * (w 3 * w 10) + (11471 / 320000000 : ℝ) * (w 3 * w 11))) + ((10899 / 320000000 : ℝ) * (w 3 * w 12) + ((2279 / 128000000 : ℝ) * (w 4 * w 4) + (11139 / 320000000 : ℝ) * (w 4 * w 5))))))) + ((((((2223 / 64000000 : ℝ) * (w 4 * w 6) + (11031 / 320000000 : ℝ) * (w 4 * w 7)) + ((10967 / 320000000 : ℝ) * (w 4 * w 8) + ((11499 / 320000000 : ℝ) * (w 4 * w 9) + (11411 / 320000000 : ℝ) * (w 4 * w 10)))) + (((11251 / 320000000 : ℝ) * (w 4 * w 11) + (2283 / 64000000 : ℝ) * (w 4 * w 12)) + ((12419 / 640000000 : ℝ) * (w 5 * w 5) + ((11627 / 320000000 : ℝ) * (w 5 * w 6) + (11863 / 320000000 : ℝ) * (w 5 * w 7))))) + ((((11351 / 320000000 : ℝ) * (w 5 * w 8) + (10763 / 320000000 : ℝ) * (w 5 * w 9)) + ((10451 / 320000000 : ℝ) * (w 5 * w 10) + ((2391 / 64000000 : ℝ) * (w 5 * w 11) + (10583 / 320000000 : ℝ) * (w 5 * w 12)))) + (((11091 / 640000000 : ℝ) * (w 6 * w 6) + ((11199 / 320000000 : ℝ) * (w 6 * w 7) + (2099 / 64000000 : ℝ) * (w 6 * w 8))) + ((11027 / 320000000 : ℝ) * (w 6 * w 9) + ((467 / 12800000 : ℝ) * (w 6 * w 10) + (2271 / 64000000 : ℝ) * (w 6 * w 11)))))) + (((((11679 / 320000000 : ℝ) * (w 6 * w 12) + (11051 / 640000000 : ℝ) * (w 7 * w 7)) + ((9611 / 320000000 : ℝ) * (w 7 * w 8) + ((11039 / 320000000 : ℝ) * (w 7 * w 9) + (2459 / 64000000 : ℝ) * (w 7 * w 10)))) + (((2171 / 64000000 : ℝ) * (w 7 * w 11) + ((12427 / 320000000 : ℝ) * (w 7 * w 12) + (9771 / 640000000 : ℝ) * (w 8 * w 8))) + ((12927 / 320000000 : ℝ) * (w 8 * w 9) + ((11751 / 320000000 : ℝ) * (w 8 * w 10) + (10759 / 320000000 : ℝ) * (w 8 * w 11))))) + ((((11979 / 320000000 : ℝ) * (w 8 * w 12) + (11987 / 640000000 : ℝ) * (w 9 * w 9)) + ((9979 / 320000000 : ℝ) * (w 9 * w 10) + ((12347 / 320000000 : ℝ) * (w 9 * w 11) + (9631 / 320000000 : ℝ) * (w 9 * w 12)))) + (((12323 / 640000000 : ℝ) * (w 10 * w 10) + ((10787 / 320000000 : ℝ) * (w 10 * w 11) + (11751 / 320000000 : ℝ) * (w 10 * w 12))) + ((12323 / 640000000 : ℝ) * (w 11 * w 11) + ((10311 / 320000000 : ℝ) * (w 11 * w 12) + (11947 / 640000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h23)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h15)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h18)) (mul_nonneg (by norm_num) (mul_nonneg h10 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h45)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h28)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h37)) (mul_nonneg (by norm_num) (mul_nonneg h19 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h45)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h39)) (mul_nonneg (by norm_num) (mul_nonneg h22 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h45)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h39)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h44)) (mul_nonneg (by norm_num) (mul_nonneg h26 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h44)) (mul_nonneg (by norm_num) (mul_nonneg h28 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h39)) (mul_nonneg (by norm_num) (mul_nonneg h31 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h45)) (mul_nonneg (by norm_num) (mul_nonneg h32 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h45))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h44)) (mul_nonneg (by norm_num) (mul_nonneg h35 h45)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h44)) (mul_nonneg (by norm_num) (mul_nonneg h39 h45))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) (mul_nonneg (by norm_num) (mul_nonneg h43 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h44 h44)) (add_nonneg square0 square1))) (add_nonneg (add_nonneg square2 (add_nonneg square3 square4)) (add_nonneg square5 (add_nonneg square6 square7)))) (add_nonneg (add_nonneg (add_nonneg square8 square9) (add_nonneg square10 (add_nonneg square11 square12))) (add_nonneg (add_nonneg square13 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut98, take098_0, take098_1, take098_2, take098_3, take098_4, take098_5, take098_6, take098_7, take098_8, take098_9, take098_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take098_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take098_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take098_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take098_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take098_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take098_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take098_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take098_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take098_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take098_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take098_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell098
end E128Session82f0.QFull
