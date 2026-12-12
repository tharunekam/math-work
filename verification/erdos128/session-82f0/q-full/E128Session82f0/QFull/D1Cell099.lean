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

def take099_0 (w : W) : W := fun i => match i.val with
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

def take099_1 (w : W) : W := fun i => match i.val with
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

def take099_2 (w : W) : W := fun i => match i.val with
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

def take099_3 (w : W) : W := fun i => match i.val with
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

def take099_4 (w : W) : W := fun i => match i.val with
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

def take099_5 (w : W) : W := fun i => match i.val with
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

def take099_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))
  | 5 => w 5
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take099_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => w 5
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take099_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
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

def take099_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | _ => w 12

def take099_10 (w : W) : W := fun i => match i.val with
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

theorem cell099 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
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
    (h42 : 0 ≤ (-(cut92 w)))
    (h43 : 0 ≤ cut101 w) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap0 : ∀ i, 0 ≤ take099_0 w i ∧ take099_0 w i ≤ w i := by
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
  have mass0 : mass (take099_0 w) = mass w / 2 := by
    norm_num [mass, take099_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap1 : ∀ i, 0 ≤ take099_1 w i ∧ take099_1 w i ≤ w i := by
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
  have mass1 : mass (take099_1 w) = mass w / 2 := by
    norm_num [mass, take099_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap2 : ∀ i, 0 ≤ take099_2 w i ∧ take099_2 w i ≤ w i := by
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
  have mass2 : mass (take099_2 w) = mass w / 2 := by
    norm_num [mass, take099_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi3 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap3 : ∀ i, 0 ≤ take099_3 w i ∧ take099_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take099_3 w) = mass w / 2 := by
    norm_num [mass, take099_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap4 : ∀ i, 0 ≤ take099_4 w i ∧ take099_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take099_4 w) = mass w / 2 := by
    norm_num [mass, take099_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap5 : ∀ i, 0 ≤ take099_5 w i ∧ take099_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take099_5 w) = mass w / 2 := by
    norm_num [mass, take099_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut92 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + (f19 w + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap6 : ∀ i, 0 ≤ take099_6 w i ∧ take099_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take099_6 w) = mass w / 2 := by
    norm_num [mass, take099_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut92 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi7 : 0 ≤ w 9 - (mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + (f18 w + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap7 : ∀ i, 0 ≤ take099_7 w i ∧ take099_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take099_7 w) = mass w / 2 := by
    norm_num [mass, take099_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi8 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut101 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap8 : ∀ i, 0 ≤ take099_8 w i ∧ take099_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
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
  have mass8 : mass (take099_8 w) = mass w / 2 := by
    norm_num [mass, take099_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi9 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f1 w) + ((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f5 w))) + (((1 / 2 : ℝ) * (f15 w) + (1 / 2 : ℝ) * (cut88 w)) + ((1 / 2 : ℝ) * ((-(cut92 w))) + (1 / 2 : ℝ) * (cut101 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap9 : ∀ i, 0 ≤ take099_9 w i ∧ take099_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take099_9 w) = mass w / 2 := by
    norm_num [mass, take099_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have hi10 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101] ; ring
  have cap10 : ∀ i, 0 ≤ take099_10 w i ∧ take099_10 w i ≤ w i := by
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
  have mass10 : mass (take099_10 w) = mass w / 2 := by
    norm_num [mass, take099_10] ; ring
  have square0 : 0 ≤ (83 / 10000000 : ℝ) * (((w 0 + (-(w 5)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (5041 / 10000000 : ℝ) * (((((6 * (w 0) + (4 * (w 1) + 2 * (w 2))) + ((-4) * (w 3) + (2 * (w 4) + (-8) * (w 5)))) + (((-(w 6)) + ((-2) * (w 7) + (-(w 8)))) + (2 * (w 9) + ((-4) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (1709 / 1250000 : ℝ) * (((((6 * (w 0) + (2 * (w 1) + (-(w 2)))) + ((-(w 3)) + (w 4 + (-2) * (w 5)))) + (((-2) * (w 6) + ((-2) * (w 7) + 4 * (w 8))) + ((5 * (w 9) + (-(w 10))) + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (33 / 5000000 : ℝ) * (((((8 * (w 0) + (3 * (w 1) + (-(w 2)))) + ((-2) * (w 3) + (w 4 + (-2) * (w 5)))) + (((-3) * (w 6) + ((-2) * (w 7) + 5 * (w 8))) + ((6 * (w 9) + (-(w 10))) + ((-4) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (151 / 2000000 : ℝ) * (((((8 * (w 0) + (8 * (w 1) + 2 * (w 2))) + (8 * (w 3) + ((-2) * (w 4) + w 5))) + (((-3) * (w 6) + ((-(w 7)) + (-5) * (w 8))) + (((-5) * (w 9) + (-8) * (w 10)) + ((-(w 11)) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (33 / 250000 : ℝ) * (((((8 * (w 0) + 3 * (w 1)) + (7 * (w 2) + (w 3 + (-6) * (w 4)))) + (((-2) * (w 6) + (4 * (w 7) + w 8)) + ((-2) * (w 9) + ((-4) * (w 10) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (7091 / 5000000 : ℝ) * (((((6 * (w 0) + 4 * (w 2)) + (2 * (w 4) + ((-5) * (w 5) + w 6))) + (((-2) * (w 7) + ((-(w 8)) + (-4) * (w 9))) + ((-4) * (w 10) + ((-(w 11)) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (437 / 10000000 : ℝ) * (((((2 * (w 0) + (4 * (w 1) + 2 * (w 2))) + ((-5) * (w 3) + ((-5) * (w 4) + (-2) * (w 5)))) + (((-3) * (w 6) + (2 * (w 7) + 2 * (w 8))) + ((8 * (w 9) + 4 * (w 10)) + ((-(w 11)) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (1679 / 10000000 : ℝ) * (((((4 * (w 0) + 2 * (w 1)) + ((-4) * (w 2) + ((-(w 3)) + 5 * (w 4)))) + ((w 5 + ((-6) * (w 7) + (-4) * (w 8))) + (6 * (w 9) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (4481 / 5000000 : ℝ) * (((((8 * (w 0) + (w 1 + 2 * (w 2))) + (4 * (w 3) + ((-3) * (w 4) + (-3) * (w 5)))) + (((-(w 6)) + (w 7 + 3 * (w 8))) + (((-2) * (w 9) + (-2) * (w 10)) + ((-4) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (10871 / 10000000 : ℝ) * (((((5 * (w 0) + 3 * (w 2)) + ((-6) * (w 4) + ((-4) * (w 5) + (-(w 6))))) + ((3 * (w 7) + (6 * (w 8) + w 9)) + (2 * (w 10) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (6387 / 5000000 : ℝ) * (((((2 * (w 0) + (3 * (w 1) + (-2) * (w 2))) + ((-(w 3)) + (2 * (w 4) + (-3) * (w 5)))) + (((-2) * (w 6) + ((-4) * (w 7) + 6 * (w 9))) + (4 * (w 10) + ((-5) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (1897 / 2500000 : ℝ) * (((((7 * (w 0) + 7 * (w 1)) + (w 3 + ((-3) * (w 4) + (-2) * (w 5)))) + (((-2) * (w 6) + ((-2) * (w 8) + 2 * (w 9))) + ((-8) * (w 10) + (w 11 + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (69 / 250000 : ℝ) * (((((5 * (w 0) + ((-3) * (w 1) + 2 * (w 2))) + ((-2) * (w 4) + ((-8) * (w 5) + 2 * (w 6)))) + ((3 * (w 7) + (2 * (w 8) + (-3) * (w 9))) + (2 * (w 10) + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square14 : 0 ≤ (1229 / 10000000 : ℝ) * (((((w 0 + w 1) + (7 * (w 3) + ((-4) * (w 5) + (-(w 7))))) + (((-5) * (w 8) + (-8) * (w 9)) + ((-(w 10)) + ((-(w 11)) + 7 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square15 : 0 ≤ (9317 / 10000000 : ℝ) * (((((8 * (w 0) + (3 * (w 1) + (-2) * (w 2))) + ((-3) * (w 3) + (3 * (w 4) + (-7) * (w 5)))) + ((w 6 + ((-3) * (w 7) + (-3) * (w 8))) + (4 * (w 9) + ((-3) * (w 10) + (-2) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square16 : 0 ≤ (18989 / 2500000 : ℝ) * (((((2 * (w 0) + w 1) + ((-(w 2)) + ((-(w 3)) + w 4))) + (((-2) * (w 5) + (-(w 7))) + ((-(w 8)) + (w 9 + (-(w 10))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((525511 / 10000000 : ℝ) * (energy (take099_0 w)) + (415627 / 10000000 : ℝ) * (energy (take099_1 w))) + ((141133 / 1250000 : ℝ) * (energy (take099_2 w)) + ((1374749 / 10000000 : ℝ) * (energy (take099_3 w)) + (399891 / 2500000 : ℝ) * (energy (take099_4 w))))) + (((1666021 / 10000000 : ℝ) * (energy (take099_5 w)) + ((3319 / 2000000 : ℝ) * (energy (take099_6 w)) + (2537 / 2000000 : ℝ) * (energy (take099_7 w)))) + ((718817 / 10000000 : ℝ) * (energy (take099_8 w)) + ((2145997 / 10000000 : ℝ) * (energy (take099_9 w)) + (39537 / 1000000 : ℝ) * (energy (take099_10 w)))))) := by
    calc
      0 ≤ ((((((((116507 / 625000 : ℝ) * ((w 0) * (f5 w)) + (175717 / 2000000 : ℝ) * ((w 0) * (f10 w))) + ((1783213 / 10000000 : ℝ) * ((w 4) * (f2 w)) + ((33501 / 400000 : ℝ) * ((w 5) * (f6 w)) + (453177 / 10000000 : ℝ) * ((w 5) * (f7 w))))) + (((1329751 / 10000000 : ℝ) * ((w 5) * (f10 w)) + (189211 / 10000000 : ℝ) * ((w 5) * (f20 w))) + ((791 / 16000 : ℝ) * ((w 5) * ((-(cut45 w)))) + ((93619 / 5000000 : ℝ) * ((w 5) * ((-(cut85 w)))) + (1599739 / 10000000 : ℝ) * ((w 5) * ((-(cut92 w)))))))) + ((((10919 / 10000000 : ℝ) * ((w 10) * (f3 w)) + (129253 / 2500000 : ℝ) * ((w 10) * ((-(cut92 w))))) + ((476537 / 10000000 : ℝ) * ((f1 w) * (f2 w)) + ((127603 / 5000000 : ℝ) * ((f1 w) * (f20 w)) + (1581547 / 10000000 : ℝ) * ((f1 w) * ((-(cut91 w))))))) + (((6711 / 312500 : ℝ) * ((f1 w) * (cut101 w)) + ((185901 / 1250000 : ℝ) * ((f2 w) * (f3 w)) + (596547 / 5000000 : ℝ) * ((f2 w) * (f4 w)))) + ((63943 / 312500 : ℝ) * ((f2 w) * (f5 w)) + ((1557677 / 5000000 : ℝ) * ((f2 w) * (f8 w)) + (849343 / 10000000 : ℝ) * ((f2 w) * (f10 w))))))) + (((((1321813 / 5000000 : ℝ) * ((f2 w) * (f13 w)) + (11537 / 400000 : ℝ) * ((f2 w) * (f14 w))) + ((1548019 / 10000000 : ℝ) * ((f2 w) * (f16 w)) + ((971139 / 10000000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + (722849 / 2000000 : ℝ) * ((f2 w) * (cut88 w))))) + (((2633979 / 10000000 : ℝ) * ((f2 w) * (cut101 w)) + (713269 / 5000000 : ℝ) * ((f3 w) * (f19 w))) + ((335431 / 10000000 : ℝ) * ((f3 w) * (cut88 w)) + ((2853 / 200000 : ℝ) * ((f5 w) * (f8 w)) + (1091599 / 10000000 : ℝ) * ((f5 w) * (f9 w)))))) + ((((365499 / 5000000 : ℝ) * ((f5 w) * (f10 w)) + (577581 / 5000000 : ℝ) * ((f5 w) * (f13 w))) + ((34649 / 5000000 : ℝ) * ((f5 w) * (f19 w)) + ((347883 / 10000000 : ℝ) * ((f5 w) * (f20 w)) + (99401 / 2000000 : ℝ) * ((f5 w) * (cut88 w))))) + (((123337 / 2500000 : ℝ) * ((f5 w) * ((-(cut91 w)))) + ((598261 / 10000000 : ℝ) * ((f5 w) * (cut101 w)) + (214979 / 2000000 : ℝ) * ((f6 w) * (f8 w)))) + ((5343 / 400000 : ℝ) * ((f6 w) * (cut101 w)) + ((57777 / 10000000 : ℝ) * ((f7 w) * (f15 w)) + (1860757 / 5000000 : ℝ) * ((f7 w) * (f19 w)))))))) + ((((((7033 / 50000 : ℝ) * ((f7 w) * (cut84 w)) + (221529 / 5000000 : ℝ) * ((f7 w) * (cut88 w))) + ((156939 / 2000000 : ℝ) * ((f7 w) * (cut101 w)) + ((508969 / 10000000 : ℝ) * ((f8 w) * (f14 w)) + (80829 / 2000000 : ℝ) * ((f8 w) * (f20 w))))) + (((122061 / 500000 : ℝ) * ((f8 w) * (cut88 w)) + (264863 / 5000000 : ℝ) * ((f8 w) * (cut101 w))) + ((1379 / 25000 : ℝ) * ((f9 w) * (f20 w)) + ((1858059 / 10000000 : ℝ) * ((f9 w) * (cut101 w)) + (85237 / 10000000 : ℝ) * ((f10 w) * (f13 w)))))) + ((((298379 / 2500000 : ℝ) * ((f10 w) * (f14 w)) + (83851 / 250000 : ℝ) * ((f10 w) * (cut88 w))) + ((2772819 / 10000000 : ℝ) * ((f10 w) * (cut101 w)) + ((850221 / 5000000 : ℝ) * ((f13 w) * ((-(cut92 w)))) + (7103 / 5000000 : ℝ) * ((f14 w) * ((-(cut92 w))))))) + (((84791 / 2500000 : ℝ) * ((f16 w) * (f18 w)) + ((27359 / 312500 : ℝ) * ((f16 w) * (f19 w)) + (7439 / 5000000 : ℝ) * ((cut88 w) * ((-(cut89 w)))))) + ((222669 / 1250000 : ℝ) * ((cut88 w) * ((-(cut92 w)))) + ((754293 / 10000000 : ℝ) * ((cut88 w) * (cut101 w)) + (371751 / 2000000 : ℝ) * (((-(cut92 w))) * (cut101 w))))))) + (((((83 / 10000000 : ℝ) * (((w 0 + (-(w 5)))) ^ 2) + (5041 / 10000000 : ℝ) * (((((6 * (w 0) + (4 * (w 1) + 2 * (w 2))) + ((-4) * (w 3) + (2 * (w 4) + (-8) * (w 5)))) + (((-(w 6)) + ((-2) * (w 7) + (-(w 8)))) + (2 * (w 9) + ((-4) * (w 11) + 2 * (w 12)))))) ^ 2)) + ((1709 / 1250000 : ℝ) * (((((6 * (w 0) + (2 * (w 1) + (-(w 2)))) + ((-(w 3)) + (w 4 + (-2) * (w 5)))) + (((-2) * (w 6) + ((-2) * (w 7) + 4 * (w 8))) + ((5 * (w 9) + (-(w 10))) + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) + ((33 / 5000000 : ℝ) * (((((8 * (w 0) + (3 * (w 1) + (-(w 2)))) + ((-2) * (w 3) + (w 4 + (-2) * (w 5)))) + (((-3) * (w 6) + ((-2) * (w 7) + 5 * (w 8))) + ((6 * (w 9) + (-(w 10))) + ((-4) * (w 11) + (-2) * (w 12)))))) ^ 2) + (151 / 2000000 : ℝ) * (((((8 * (w 0) + (8 * (w 1) + 2 * (w 2))) + (8 * (w 3) + ((-2) * (w 4) + w 5))) + (((-3) * (w 6) + ((-(w 7)) + (-5) * (w 8))) + (((-5) * (w 9) + (-8) * (w 10)) + ((-(w 11)) + 2 * (w 12)))))) ^ 2)))) + (((33 / 250000 : ℝ) * (((((8 * (w 0) + 3 * (w 1)) + (7 * (w 2) + (w 3 + (-6) * (w 4)))) + (((-2) * (w 6) + (4 * (w 7) + w 8)) + ((-2) * (w 9) + ((-4) * (w 10) + (-2) * (w 12)))))) ^ 2) + ((7091 / 5000000 : ℝ) * (((((6 * (w 0) + 4 * (w 2)) + (2 * (w 4) + ((-5) * (w 5) + w 6))) + (((-2) * (w 7) + ((-(w 8)) + (-4) * (w 9))) + ((-4) * (w 10) + ((-(w 11)) + 3 * (w 12)))))) ^ 2) + (437 / 10000000 : ℝ) * (((((2 * (w 0) + (4 * (w 1) + 2 * (w 2))) + ((-5) * (w 3) + ((-5) * (w 4) + (-2) * (w 5)))) + (((-3) * (w 6) + (2 * (w 7) + 2 * (w 8))) + ((8 * (w 9) + 4 * (w 10)) + ((-(w 11)) + (-5) * (w 12)))))) ^ 2))) + ((1679 / 10000000 : ℝ) * (((((4 * (w 0) + 2 * (w 1)) + ((-4) * (w 2) + ((-(w 3)) + 5 * (w 4)))) + ((w 5 + ((-6) * (w 7) + (-4) * (w 8))) + (6 * (w 9) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) + ((4481 / 5000000 : ℝ) * (((((8 * (w 0) + (w 1 + 2 * (w 2))) + (4 * (w 3) + ((-3) * (w 4) + (-3) * (w 5)))) + (((-(w 6)) + (w 7 + 3 * (w 8))) + (((-2) * (w 9) + (-2) * (w 10)) + ((-4) * (w 11) + 2 * (w 12)))))) ^ 2) + (10871 / 10000000 : ℝ) * (((((5 * (w 0) + 3 * (w 2)) + ((-6) * (w 4) + ((-4) * (w 5) + (-(w 6))))) + ((3 * (w 7) + (6 * (w 8) + w 9)) + (2 * (w 10) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2))))) + ((((6387 / 5000000 : ℝ) * (((((2 * (w 0) + (3 * (w 1) + (-2) * (w 2))) + ((-(w 3)) + (2 * (w 4) + (-3) * (w 5)))) + (((-2) * (w 6) + ((-4) * (w 7) + 6 * (w 9))) + (4 * (w 10) + ((-5) * (w 11) + 2 * (w 12)))))) ^ 2) + (1897 / 2500000 : ℝ) * (((((7 * (w 0) + 7 * (w 1)) + (w 3 + ((-3) * (w 4) + (-2) * (w 5)))) + (((-2) * (w 6) + ((-2) * (w 8) + 2 * (w 9))) + ((-8) * (w 10) + (w 11 + (-3) * (w 12)))))) ^ 2)) + ((69 / 250000 : ℝ) * (((((5 * (w 0) + ((-3) * (w 1) + 2 * (w 2))) + ((-2) * (w 4) + ((-8) * (w 5) + 2 * (w 6)))) + ((3 * (w 7) + (2 * (w 8) + (-3) * (w 9))) + (2 * (w 10) + ((-(w 11)) + w 12))))) ^ 2) + ((1229 / 10000000 : ℝ) * (((((w 0 + w 1) + (7 * (w 3) + ((-4) * (w 5) + (-(w 7))))) + (((-5) * (w 8) + (-8) * (w 9)) + ((-(w 10)) + ((-(w 11)) + 7 * (w 12)))))) ^ 2) + (9317 / 10000000 : ℝ) * (((((8 * (w 0) + (3 * (w 1) + (-2) * (w 2))) + ((-3) * (w 3) + (3 * (w 4) + (-7) * (w 5)))) + ((w 6 + ((-3) * (w 7) + (-3) * (w 8))) + (4 * (w 9) + ((-3) * (w 10) + (-2) * (w 11)))))) ^ 2)))) + (((18989 / 2500000 : ℝ) * (((((2 * (w 0) + w 1) + ((-(w 2)) + ((-(w 3)) + w 4))) + (((-2) * (w 5) + (-(w 7))) + ((-(w 8)) + (w 9 + (-(w 10))))))) ^ 2) + ((8753 / 640000000 : ℝ) * (w 0 * w 0) + (7861 / 320000000 : ℝ) * (w 0 * w 1))) + ((8429 / 320000000 : ℝ) * (w 0 * w 2) + ((8201 / 320000000 : ℝ) * (w 0 * w 3) + (10177 / 320000000 : ℝ) * (w 0 * w 4)))))))) + (((((((6333 / 320000000 : ℝ) * (w 0 * w 5) + (9977 / 320000000 : ℝ) * (w 0 * w 6)) + ((8177 / 320000000 : ℝ) * (w 0 * w 7) + ((8529 / 320000000 : ℝ) * (w 0 * w 8) + (8093 / 320000000 : ℝ) * (w 0 * w 9)))) + (((9569 / 320000000 : ℝ) * (w 0 * w 10) + (8213 / 320000000 : ℝ) * (w 0 * w 11)) + ((10721 / 320000000 : ℝ) * (w 0 * w 12) + ((8761 / 640000000 : ℝ) * (w 1 * w 1) + (7921 / 320000000 : ℝ) * (w 1 * w 2))))) + ((((8141 / 320000000 : ℝ) * (w 1 * w 3) + (10117 / 320000000 : ℝ) * (w 1 * w 4)) + ((8641 / 320000000 : ℝ) * (w 1 * w 5) + ((1849 / 64000000 : ℝ) * (w 1 * w 6) + (7957 / 320000000 : ℝ) * (w 1 * w 7)))) + (((8533 / 320000000 : ℝ) * (w 1 * w 8) + ((9537 / 320000000 : ℝ) * (w 1 * w 9) + (8773 / 320000000 : ℝ) * (w 1 * w 10))) + ((8857 / 320000000 : ℝ) * (w 1 * w 11) + ((9381 / 320000000 : ℝ) * (w 1 * w 12) + (8233 / 640000000 : ℝ) * (w 2 * w 2)))))) + (((((8581 / 320000000 : ℝ) * (w 2 * w 3) + (10333 / 320000000 : ℝ) * (w 2 * w 4)) + ((7289 / 320000000 : ℝ) * (w 2 * w 5) + ((9653 / 320000000 : ℝ) * (w 2 * w 6) + (8333 / 320000000 : ℝ) * (w 2 * w 7)))) + (((8973 / 320000000 : ℝ) * (w 2 * w 8) + ((8313 / 320000000 : ℝ) * (w 2 * w 9) + (9181 / 320000000 : ℝ) * (w 2 * w 10))) + ((8721 / 320000000 : ℝ) * (w 2 * w 11) + ((9661 / 320000000 : ℝ) * (w 2 * w 12) + (8161 / 640000000 : ℝ) * (w 3 * w 3))))) + ((((8249 / 320000000 : ℝ) * (w 3 * w 4) + (8469 / 320000000 : ℝ) * (w 3 * w 5)) + ((1789 / 64000000 : ℝ) * (w 3 * w 6) + ((9417 / 320000000 : ℝ) * (w 3 * w 7) + (9833 / 320000000 : ℝ) * (w 3 * w 8)))) + (((10133 / 320000000 : ℝ) * (w 3 * w 9) + ((10201 / 320000000 : ℝ) * (w 3 * w 10) + (8973 / 320000000 : ℝ) * (w 3 * w 11))) + ((8153 / 320000000 : ℝ) * (w 3 * w 12) + ((7889 / 640000000 : ℝ) * (w 4 * w 4) + (8941 / 320000000 : ℝ) * (w 4 * w 5))))))) + ((((((8009 / 320000000 : ℝ) * (w 4 * w 6) + (9121 / 320000000 : ℝ) * (w 4 * w 7)) + ((1773 / 64000000 : ℝ) * (w 4 * w 8) + ((1993 / 64000000 : ℝ) * (w 4 * w 9) + (9297 / 320000000 : ℝ) * (w 4 * w 10)))) + (((8229 / 320000000 : ℝ) * (w 4 * w 11) + (1693 / 64000000 : ℝ) * (w 4 * w 12)) + ((12617 / 640000000 : ℝ) * (w 5 * w 5) + ((8613 / 320000000 : ℝ) * (w 5 * w 6) + (8637 / 320000000 : ℝ) * (w 5 * w 7))))) + ((((9181 / 320000000 : ℝ) * (w 5 * w 8) + (11081 / 320000000 : ℝ) * (w 5 * w 9)) + ((373 / 12800000 : ℝ) * (w 5 * w 10) + ((9953 / 320000000 : ℝ) * (w 5 * w 11) + (7149 / 320000000 : ℝ) * (w 5 * w 12)))) + (((8513 / 640000000 : ℝ) * (w 6 * w 6) + ((9401 / 320000000 : ℝ) * (w 6 * w 7) + (9337 / 320000000 : ℝ) * (w 6 * w 8))) + ((1793 / 64000000 : ℝ) * (w 6 * w 9) + ((8969 / 320000000 : ℝ) * (w 6 * w 10) + (8701 / 320000000 : ℝ) * (w 6 * w 11)))))) + (((((8489 / 320000000 : ℝ) * (w 6 * w 12) + (1853 / 128000000 : ℝ) * (w 7 * w 7)) + ((9297 / 320000000 : ℝ) * (w 7 * w 8) + ((7997 / 320000000 : ℝ) * (w 7 * w 9) + (8833 / 320000000 : ℝ) * (w 7 * w 10)))) + (((9429 / 320000000 : ℝ) * (w 7 * w 11) + ((8769 / 320000000 : ℝ) * (w 7 * w 12) + (1661 / 128000000 : ℝ) * (w 8 * w 8))) + ((1433 / 64000000 : ℝ) * (w 8 * w 9) + ((8353 / 320000000 : ℝ) * (w 8 * w 10) + (9429 / 320000000 : ℝ) * (w 8 * w 11))))) + ((((9377 / 320000000 : ℝ) * (w 8 * w 12) + (8009 / 640000000 : ℝ) * (w 9 * w 9)) + ((7437 / 320000000 : ℝ) * (w 9 * w 10) + ((9153 / 320000000 : ℝ) * (w 9 * w 11) + (9773 / 320000000 : ℝ) * (w 9 * w 12)))) + (((8657 / 640000000 : ℝ) * (w 10 * w 10) + ((8517 / 320000000 : ℝ) * (w 10 * w 11) + (9809 / 320000000 : ℝ) * (w 10 * w 12))) + ((9849 / 640000000 : ℝ) * (w 11 * w 11) + ((7717 / 320000000 : ℝ) * (w 11 * w 12) + (9169 / 640000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h18)) (mul_nonneg (by norm_num) (mul_nonneg h0 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h19)) (mul_nonneg (by norm_num) (mul_nonneg h5 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h23)) (mul_nonneg (by norm_num) (mul_nonneg h5 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h38)) (mul_nonneg (by norm_num) (mul_nonneg h5 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h16)) (mul_nonneg (by norm_num) (mul_nonneg h10 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (mul_nonneg (by norm_num) (mul_nonneg h15 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h21)) (mul_nonneg (by norm_num) (mul_nonneg h18 h22)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h43)) (mul_nonneg (by norm_num) (mul_nonneg h19 h21)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h28)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h37)) (mul_nonneg (by norm_num) (mul_nonneg h20 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h27)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (mul_nonneg (by norm_num) (mul_nonneg h21 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h43)) (mul_nonneg (by norm_num) (mul_nonneg h23 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h42)) (mul_nonneg (by norm_num) (mul_nonneg h27 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (mul_nonneg (by norm_num) (mul_nonneg h39 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h43)) (mul_nonneg (by norm_num) (mul_nonneg h42 h43))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg square0 square1) (add_nonneg square2 (add_nonneg square3 square4))) (add_nonneg (add_nonneg square5 (add_nonneg square6 square7)) (add_nonneg square8 (add_nonneg square9 square10)))) (add_nonneg (add_nonneg (add_nonneg square11 square12) (add_nonneg square13 (add_nonneg square14 square15))) (add_nonneg (add_nonneg square16 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, take099_0, take099_1, take099_2, take099_3, take099_4, take099_5, take099_6, take099_7, take099_8, take099_9, take099_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take099_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take099_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take099_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take099_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take099_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take099_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take099_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take099_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take099_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take099_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take099_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell099
end E128Session82f0.QFull
