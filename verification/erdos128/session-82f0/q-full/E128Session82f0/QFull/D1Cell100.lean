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

def take100_0 (w : W) : W := fun i => match i.val with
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

def take100_1 (w : W) : W := fun i => match i.val with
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

def take100_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => 0
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 4 + w 6) + (w 7 + w 11))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take100_3 (w : W) : W := fun i => match i.val with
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

def take100_4 (w : W) : W := fun i => match i.val with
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

def take100_5 (w : W) : W := fun i => match i.val with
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

def take100_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 4 + w 5) + (w 6 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take100_7 (w : W) : W := fun i => match i.val with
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

def take100_8 (w : W) : W := fun i => match i.val with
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

def take100_9 (w : W) : W := fun i => match i.val with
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

def take100_10 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => w 5
  | 6 => mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take100_11 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + (w 4 + w 6)) + (w 8 + (w 10 + w 12)))
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take100_12 (w : W) : W := fun i => match i.val with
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

def take100_13 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 2 => w 2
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

theorem cell100 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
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
    (_h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ (-(cut92 w)))
    (h43 : 0 ≤ (-(cut101 w)))
    (h44 : 0 ≤ cut102 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10))) := by
    calc
      0 ≤ (((f2 w + f5 w) + (f6 w + f18 w)) + (((-(cut92 w)) + cut102 w) + (w 2 + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))) := by
    calc
      0 ≤ (cut102 w + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap0 : ∀ i, 0 ≤ take100_0 w i ∧ take100_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take100_0 w) = mass w / 2 := by
    norm_num [mass, take100_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f5 w + f6 w)) + ((f18 w + (-(cut92 w))) + (cut102 w + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))) := by
    calc
      0 ≤ (((-(cut85 w)) + cut88 w) + (cut102 w + w 2)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap1 : ∀ i, 0 ≤ take100_1 w i ∧ take100_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take100_1 w) = mass w / 2 := by
    norm_num [mass, take100_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + w 6) + (w 7 + w 11)) := by
    calc
      0 ≤ ((f2 w + (f5 w + f6 w)) + ((f18 w + (-(cut91 w))) + (cut102 w + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi2 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 6) + (w 7 + w 11))) := by
    calc
      0 ≤ (-(cut92 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap2 : ∀ i, 0 ≤ take100_2 w i ∧ take100_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take100_2 w) = mass w / 2 := by
    norm_num [mass, take100_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap3 : ∀ i, 0 ≤ take100_3 w i ∧ take100_3 w i ≤ w i := by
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
  have mass3 : mass (take100_3 w) = mass w / 2 := by
    norm_num [mass, take100_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap4 : ∀ i, 0 ≤ take100_4 w i ∧ take100_4 w i ≤ w i := by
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
  have mass4 : mass (take100_4 w) = mass w / 2 := by
    norm_num [mass, take100_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap5 : ∀ i, 0 ≤ take100_5 w i ∧ take100_5 w i ≤ w i := by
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
  have mass5 : mass (take100_5 w) = mass w / 2 := by
    norm_num [mass, take100_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ (f18 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut102 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap6 : ∀ i, 0 ≤ take100_6 w i ∧ take100_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass6 : mass (take100_6 w) = mass w / 2 := by
    norm_num [mass, take100_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 4 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f5 w)) + ((1 / 4 : ℝ) * (f6 w) + ((1 / 2 : ℝ) * (f13 w) + f18 w))) + (((1 / 4 : ℝ) * (f20 w) + (1 / 4 : ℝ) * (cut88 w)) + ((3 / 4 : ℝ) * ((-(cut101 w))) + ((3 / 4 : ℝ) * (cut102 w) + (1 / 16 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut102 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap7 : ∀ i, 0 ≤ take100_7 w i ∧ take100_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take100_7 w) = mass w / 2 := by
    norm_num [mass, take100_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + 2 * (f18 w))) + (((-(cut92 w)) + cut102 w) + (w 2 + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f7 w) + (1 / 2 : ℝ) * (f10 w))) + (((1 / 2 : ℝ) * (f19 w) + (1 / 2 : ℝ) * (cut88 w)) + ((1 / 2 : ℝ) * ((-(cut101 w))) + (1 / 2 : ℝ) * (cut102 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap8 : ∀ i, 0 ≤ take100_8 w i ∧ take100_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass8 : mass (take100_8 w) = mass w / 2 := by
    norm_num [mass, take100_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut92 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi9 : 0 ≤ w 4 - (mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + (f19 w + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap9 : ∀ i, 0 ≤ take100_9 w i ∧ take100_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take100_9 w) = mass w / 2 := by
    norm_num [mass, take100_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut92 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi10 : 0 ≤ w 6 - (mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((3 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f6 w)) + (f7 w + f18 w)) + (((1 / 2 : ℝ) * (f20 w) + (1 / 2 : ℝ) * (cut102 w)) + ((1 / 2 : ℝ) * (w 2) + (1 / 2 : ℝ) * (w 3)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap10 : ∀ i, 0 ≤ take100_10 w i ∧ take100_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take100_10 w) = mass w / 2 := by
    norm_num [mass, take100_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut85 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi11 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 4 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((3 / 2 : ℝ) * (f2 w) + (3 / 2 : ℝ) * (f6 w)) + (f18 w + (1 / 2 : ℝ) * (f20 w))) + (((-(cut92 w)) + (3 / 2 : ℝ) * (cut102 w)) + ((1 / 2 : ℝ) * (w 2) + (1 / 2 : ℝ) * (w 3)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap11 : ∀ i, 0 ≤ take100_11 w i ∧ take100_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take100_11 w) = mass w / 2 := by
    norm_num [mass, take100_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi12 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((1 / 3 : ℝ) * (f2 w) + (2 / 3 : ℝ) * (f5 w)) + ((1 / 3 : ℝ) * (f6 w) + ((2 / 3 : ℝ) * (f13 w) + f18 w))) + (((1 / 3 : ℝ) * (f20 w) + (1 / 3 : ℝ) * (cut88 w)) + (2 * (cut102 w) + ((1 / 3 : ℝ) * (w 2) + (1 / 24 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap12 : ∀ i, 0 ≤ take100_12 w i ∧ take100_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take100_12 w) = mass w / 2 := by
    norm_num [mass, take100_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have hi13 : 0 ≤ w 1 - (mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((f2 w + f6 w) + ((1 / 2 : ℝ) * (f18 w) + (1 / 2 : ℝ) * (f20 w))) + (((1 / 2 : ℝ) * ((-(cut92 w))) + cut102 w) + (w 2 + ((1 / 2 : ℝ) * (w 5) + (1 / 16 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102] ; ring
  have cap13 : ∀ i, 0 ≤ take100_13 w i ∧ take100_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
    · exact ⟨hw _, le_rfl⟩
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
  have mass13 : mass (take100_13 w) = mass w / 2 := by
    norm_num [mass, take100_13] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((3 / 500 : ℝ) * (energy (take100_0 w)) + ((101 / 500 : ℝ) * (energy (take100_1 w)) + (77 / 1000 : ℝ) * (energy (take100_2 w)))) + (((197 / 500 : ℝ) * (energy (take100_3 w)) + (1 / 1000 : ℝ) * (energy (take100_4 w))) + ((11 / 500 : ℝ) * (energy (take100_5 w)) + (21 / 200 : ℝ) * (energy (take100_6 w))))) + (((47 / 1000 : ℝ) * (energy (take100_7 w)) + ((47 / 1000 : ℝ) * (energy (take100_8 w)) + (9 / 1000 : ℝ) * (energy (take100_9 w)))) + (((27 / 1000 : ℝ) * (energy (take100_10 w)) + (2 / 125 : ℝ) * (energy (take100_11 w))) + ((41 / 1000 : ℝ) * (energy (take100_12 w)) + (3 / 500 : ℝ) * (energy (take100_13 w)))))) := by
    calc
      0 ≤ ((((((((16 / 125 : ℝ) * ((w 2) * (f2 w)) + (31 / 1000 : ℝ) * ((w 2) * (f18 w))) + ((3 / 250 : ℝ) * ((w 2) * (f19 w)) + ((3 / 250 : ℝ) * ((w 2) * ((-(cut91 w)))) + (167 / 1000 : ℝ) * ((w 5) * (f5 w))))) + (((11 / 200 : ℝ) * ((w 5) * (f7 w)) + (53 / 1000 : ℝ) * ((w 5) * (f10 w))) + ((113 / 1000 : ℝ) * ((w 5) * (f12 w)) + ((19 / 500 : ℝ) * ((w 5) * (f14 w)) + (39 / 100 : ℝ) * ((w 5) * (f20 w)))))) + ((((207 / 1000 : ℝ) * ((w 5) * (cut88 w)) + (17 / 125 : ℝ) * ((w 5) * ((-(cut92 w))))) + ((131 / 500 : ℝ) * ((w 5) * ((-(cut101 w)))) + ((623 / 1000 : ℝ) * ((w 5) * (cut102 w)) + (127 / 1000 : ℝ) * ((f1 w) * (f2 w))))) + (((111 / 500 : ℝ) * ((f2 w) * (f3 w)) + (29 / 125 : ℝ) * ((f2 w) * (f10 w))) + ((88 / 125 : ℝ) * ((f2 w) * (f19 w)) + ((3 / 25 : ℝ) * ((f2 w) * (f20 w)) + (671 / 1000 : ℝ) * ((f2 w) * (cut84 w))))))) + (((((243 / 1000 : ℝ) * ((f2 w) * ((-(cut85 w)))) + (29 / 250 : ℝ) * ((f2 w) * (cut88 w))) + ((1 / 10 : ℝ) * ((f2 w) * ((-(cut92 w)))) + ((97 / 1000 : ℝ) * ((f3 w) * (f14 w)) + (57 / 125 : ℝ) * ((f4 w) * (cut102 w))))) + (((219 / 1000 : ℝ) * ((f5 w) * (f13 w)) + (493 / 1000 : ℝ) * ((f5 w) * (f14 w))) + ((26 / 125 : ℝ) * ((f5 w) * (f18 w)) + ((231 / 1000 : ℝ) * ((f5 w) * (f20 w)) + (69 / 250 : ℝ) * ((f6 w) * (f6 w)))))) + ((((111 / 500 : ℝ) * ((f6 w) * (f10 w)) + (7 / 50 : ℝ) * ((f6 w) * (f18 w))) + ((179 / 1000 : ℝ) * ((f6 w) * (f19 w)) + ((67 / 1000 : ℝ) * ((f6 w) * (f20 w)) + (7 / 200 : ℝ) * ((f6 w) * (cut84 w))))) + (((73 / 500 : ℝ) * ((f7 w) * (f14 w)) + (389 / 1000 : ℝ) * ((f7 w) * (f19 w))) + ((67 / 250 : ℝ) * ((f7 w) * (cut84 w)) + ((37 / 500 : ℝ) * ((f7 w) * (cut102 w)) + (77 / 1000 : ℝ) * ((f10 w) * (f10 w)))))))) + ((((((26 / 125 : ℝ) * ((f10 w) * (f18 w)) + (77 / 1000 : ℝ) * ((f10 w) * (f19 w))) + ((11 / 250 : ℝ) * ((f10 w) * (cut84 w)) + ((43 / 125 : ℝ) * ((f10 w) * (cut102 w)) + (207 / 500 : ℝ) * ((f11 w) * (cut102 w))))) + (((99 / 200 : ℝ) * ((f12 w) * (cut102 w)) + (11 / 200 : ℝ) * ((f13 w) * (f13 w))) + ((11 / 200 : ℝ) * ((f13 w) * (f20 w)) + ((9 / 125 : ℝ) * ((f13 w) * ((-(cut45 w)))) + (11 / 100 : ℝ) * ((f13 w) * (cut102 w)))))) + ((((383 / 1000 : ℝ) * ((f14 w) * (f18 w)) + (413 / 1000 : ℝ) * ((f14 w) * (cut102 w))) + ((27 / 1000 : ℝ) * ((f15 w) * (f15 w)) + ((207 / 1000 : ℝ) * ((f17 w) * (cut102 w)) + (883 / 1000 : ℝ) * ((f18 w) * (f19 w))))) + (((219 / 1000 : ℝ) * ((f18 w) * (f20 w)) + (79 / 125 : ℝ) * ((f18 w) * (cut84 w))) + ((11 / 200 : ℝ) * ((f18 w) * (cut88 w)) + ((109 / 500 : ℝ) * ((f19 w) * (f20 w)) + (66 / 125 : ℝ) * ((f19 w) * ((-(cut91 w))))))))) + (((((463 / 500 : ℝ) * ((f19 w) * (cut102 w)) + (23 / 200 : ℝ) * ((f20 w) * (f20 w))) + ((97 / 1000 : ℝ) * ((f20 w) * (cut84 w)) + ((2 / 5 : ℝ) * ((f20 w) * ((-(cut92 w)))) + (37 / 200 : ℝ) * ((f20 w) * (cut102 w))))) + (((727 / 1000 : ℝ) * ((cut84 w) * ((-(cut91 w)))) + (181 / 1000 : ℝ) * ((cut88 w) * (cut102 w))) + ((19 / 100 : ℝ) * (((-(cut92 w))) * ((-(cut92 w)))) + ((97 / 250 : ℝ) * ((cut102 w) * (cut102 w)) + (33 / 8000 : ℝ) * (w 0 * w 0))))) + ((((1 / 125 : ℝ) * (w 0 * w 1) + (317 / 4000 : ℝ) * (w 0 * w 2)) + ((31 / 4000 : ℝ) * (w 0 * w 3) + ((29 / 4000 : ℝ) * (w 0 * w 4) + (59 / 8000 : ℝ) * (w 0 * w 5)))) + (((51 / 8000 : ℝ) * (w 0 * w 6) + (49 / 8000 : ℝ) * (w 0 * w 7)) + ((13 / 1600 : ℝ) * (w 0 * w 8) + ((3 / 500 : ℝ) * (w 0 * w 9) + (13 / 1600 : ℝ) * (w 0 * w 10)))))))) + (((((((19 / 4000 : ℝ) * (w 0 * w 11) + (1 / 125 : ℝ) * (w 0 * w 12)) + ((31 / 8000 : ℝ) * (w 1 * w 1) + ((7 / 1000 : ℝ) * (w 1 * w 2) + (3 / 400 : ℝ) * (w 1 * w 3)))) + (((1 / 125 : ℝ) * (w 1 * w 4) + (57 / 8000 : ℝ) * (w 1 * w 5)) + ((57 / 8000 : ℝ) * (w 1 * w 6) + ((11 / 1600 : ℝ) * (w 1 * w 7) + (63 / 8000 : ℝ) * (w 1 * w 8))))) + ((((27 / 4000 : ℝ) * (w 1 * w 9) + (63 / 8000 : ℝ) * (w 1 * w 10)) + ((11 / 2000 : ℝ) * (w 1 * w 11) + ((27 / 4000 : ℝ) * (w 1 * w 12) + (1 / 320 : ℝ) * (w 2 * w 2)))) + (((27 / 4000 : ℝ) * (w 2 * w 3) + (37 / 4000 : ℝ) * (w 2 * w 4)) + ((59 / 8000 : ℝ) * (w 2 * w 5) + ((3 / 320 : ℝ) * (w 2 * w 6) + (57 / 8000 : ℝ) * (w 2 * w 7)))))) + (((((57 / 8000 : ℝ) * (w 2 * w 8) + (7 / 1000 : ℝ) * (w 2 * w 9)) + ((57 / 8000 : ℝ) * (w 2 * w 10) + ((27 / 4000 : ℝ) * (w 2 * w 11) + (1 / 200 : ℝ) * (w 2 * w 12)))) + (((29 / 8000 : ℝ) * (w 3 * w 3) + (7 / 800 : ℝ) * (w 3 * w 4)) + ((11 / 1600 : ℝ) * (w 3 * w 5) + ((71 / 8000 : ℝ) * (w 3 * w 6) + (53 / 8000 : ℝ) * (w 3 * w 7))))) + ((((61 / 8000 : ℝ) * (w 3 * w 8) + (3 / 400 : ℝ) * (w 3 * w 9)) + ((53 / 8000 : ℝ) * (w 3 * w 10) + ((29 / 4000 : ℝ) * (w 3 * w 11) + (9 / 2000 : ℝ) * (w 3 * w 12)))) + (((1 / 320 : ℝ) * (w 4 * w 4) + (59 / 8000 : ℝ) * (w 4 * w 5)) + ((51 / 8000 : ℝ) * (w 4 * w 6) + ((57 / 8000 : ℝ) * (w 4 * w 7) + (57 / 8000 : ℝ) * (w 4 * w 8))))))) + ((((((1 / 125 : ℝ) * (w 4 * w 9) + (41 / 8000 : ℝ) * (w 4 * w 10)) + ((27 / 4000 : ℝ) * (w 4 * w 11) + ((3 / 500 : ℝ) * (w 4 * w 12) + (437 / 4000 : ℝ) * (w 5 * w 5)))) + (((3 / 400 : ℝ) * (w 5 * w 6) + (29 / 4000 : ℝ) * (w 5 * w 7)) + ((29 / 4000 : ℝ) * (w 5 * w 8) + ((49 / 8000 : ℝ) * (w 5 * w 9) + (1 / 160 : ℝ) * (w 5 * w 10))))) + ((((71 / 8000 : ℝ) * (w 5 * w 11) + (49 / 8000 : ℝ) * (w 5 * w 12)) + ((13 / 4000 : ℝ) * (w 6 * w 6) + ((29 / 4000 : ℝ) * (w 6 * w 7) + (1 / 160 : ℝ) * (w 6 * w 8)))) + (((49 / 8000 : ℝ) * (w 6 * w 9) + (21 / 4000 : ℝ) * (w 6 * w 10)) + ((63 / 8000 : ℝ) * (w 6 * w 11) + ((57 / 8000 : ℝ) * (w 6 * w 12) + (1 / 250 : ℝ) * (w 7 * w 7)))))) + (((((3 / 500 : ℝ) * (w 7 * w 8) + (63 / 8000 : ℝ) * (w 7 * w 9)) + ((7 / 1000 : ℝ) * (w 7 * w 10) + ((69 / 8000 : ℝ) * (w 7 * w 11) + (11 / 1600 : ℝ) * (w 7 * w 12)))) + (((1 / 250 : ℝ) * (w 8 * w 8) + (47 / 8000 : ℝ) * (w 8 * w 9)) + ((7 / 1000 : ℝ) * (w 8 * w 10) + ((9 / 1600 : ℝ) * (w 8 * w 11) + (63 / 8000 : ℝ) * (w 8 * w 12))))) + ((((31 / 8000 : ℝ) * (w 9 * w 9) + (63 / 8000 : ℝ) * (w 9 * w 10)) + ((3 / 400 : ℝ) * (w 9 * w 11) + ((27 / 4000 : ℝ) * (w 9 * w 12) + (3 / 1000 : ℝ) * (w 10 * w 10)))) + (((69 / 8000 : ℝ) * (w 10 * w 11) + (11 / 1600 : ℝ) * (w 10 * w 12)) + ((29 / 8000 : ℝ) * (w 11 * w 11) + ((3 / 400 : ℝ) * (w 11 * w 12) + (31 / 8000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h15)) (mul_nonneg (by norm_num) (mul_nonneg h2 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h41)) (mul_nonneg (by norm_num) (mul_nonneg h5 h18))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h20)) (mul_nonneg (by norm_num) (mul_nonneg h5 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h27)) (mul_nonneg (by norm_num) (mul_nonneg h5 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h39)) (mul_nonneg (by norm_num) (mul_nonneg h5 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h44)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h27)) (mul_nonneg (by norm_num) (mul_nonneg h17 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h26)) (mul_nonneg (by norm_num) (mul_nonneg h18 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (mul_nonneg (by norm_num) (mul_nonneg h19 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h27)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h44)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h44)) (mul_nonneg (by norm_num) (mul_nonneg h24 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h44)) (mul_nonneg (by norm_num) (mul_nonneg h26 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h26 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h31)) (mul_nonneg (by norm_num) (mul_nonneg h27 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h44)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (mul_nonneg (by norm_num) (mul_nonneg h31 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h44)) (mul_nonneg (by norm_num) (mul_nonneg h33 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h42)) (mul_nonneg (by norm_num) (mul_nonneg h33 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h41)) (mul_nonneg (by norm_num) (mul_nonneg h39 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h44 h44)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, take100_0, take100_1, take100_2, take100_3, take100_4, take100_5, take100_6, take100_7, take100_8, take100_9, take100_10, take100_11, take100_12, take100_13] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take100_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take100_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take100_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take100_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take100_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take100_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take100_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take100_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take100_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take100_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take100_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take100_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take100_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take100_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13]
#print axioms cell100
end E128Session82f0.QFull
