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

def take115_0 (w : W) : W := fun i => match i.val with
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

def take115_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take115_2 (w : W) : W := fun i => match i.val with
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

def take115_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))

def take115_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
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
  | _ => mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))

def take115_5 (w : W) : W := fun i => match i.val with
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

def take115_6 (w : W) : W := fun i => match i.val with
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

def take115_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take115_8 (w : W) : W := fun i => match i.val with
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

def take115_9 (w : W) : W := fun i => match i.val with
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

def take115_10 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 2 + w 3) + (w 4 + (w 9 + w 12)))
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take115_11 (w : W) : W := fun i => match i.val with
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

def take115_12 (w : W) : W := fun i => match i.val with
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

theorem cell115 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ (-(cut0 w)))
    (_h35 : 0 ≤ (-(cut45 w)))
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ (-(cut107 w)))
    (h41 : 0 ≤ cut115 w)
    (h42 : 0 ≤ cut116 w)
    (h43 : 0 ≤ (-(cut117 w))) : Good w := by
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
      0 ≤ ((f2 w + (f5 w + f10 w)) + ((f13 w + (-(cut88 w))) + ((-(cut107 w)) + w 0))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut116 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap0 : ∀ i, 0 ≤ take115_0 w i ∧ take115_0 w i ≤ w i := by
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
  have mass0 : mass (take115_0 w) = mass w / 2 := by
    norm_num [mass, take115_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut116 w + w 8) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi1 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut88 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap1 : ∀ i, 0 ≤ take115_1 w i ∧ take115_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take115_1 w) = mass w / 2 := by
    norm_num [mass, take115_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut117 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi2 : 0 ≤ w 10 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap2 : ∀ i, 0 ≤ take115_2 w i ∧ take115_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take115_2 w) = mass w / 2 := by
    norm_num [mass, take115_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut116 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f1 w) + ((1 / 2 : ℝ) * (f3 w) + (1 / 2 : ℝ) * (f5 w))) + ((1 / 2 : ℝ) * (f6 w) + ((1 / 2 : ℝ) * ((-(cut88 w))) + (1 / 2 : ℝ) * (w 2)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap3 : ∀ i, 0 ≤ take115_3 w i ∧ take115_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take115_3 w) = mass w / 2 := by
    norm_num [mass, take115_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi4 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f1 w + f2 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap4 : ∀ i, 0 ≤ take115_4 w i ∧ take115_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
  have mass4 : mass (take115_4 w) = mass w / 2 := by
    norm_num [mass, take115_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi5 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut117 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap5 : ∀ i, 0 ≤ take115_5 w i ∧ take115_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take115_5 w) = mass w / 2 := by
    norm_num [mass, take115_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap6 : ∀ i, 0 ≤ take115_6 w i ∧ take115_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take115_6 w) = mass w / 2 := by
    norm_num [mass, take115_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (cut84 w + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi7 : 0 ≤ w 4 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap7 : ∀ i, 0 ≤ take115_7 w i ∧ take115_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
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
  have mass7 : mass (take115_7 w) = mass w / 2 := by
    norm_num [mass, take115_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi8 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((-(cut107 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap8 : ∀ i, 0 ≤ take115_8 w i ∧ take115_8 w i ≤ w i := by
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
  have mass8 : mass (take115_8 w) = mass w / 2 := by
    norm_num [mass, take115_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi9 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap9 : ∀ i, 0 ≤ take115_9 w i ∧ take115_9 w i ≤ w i := by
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
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take115_9 w) = mass w / 2 := by
    norm_num [mass, take115_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 2 + w 3) + (w 4 + (w 9 + w 12))) := by
    calc
      0 ≤ (((f2 w + f13 w) + ((1 / 2 : ℝ) * (f18 w) + (1 / 2 : ℝ) * (f20 w))) + (((-(cut88 w)) + cut116 w) + ((1 / 2 : ℝ) * ((-(cut117 w))) + (1 / 16 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi10 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + w 3) + (w 4 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap10 : ∀ i, 0 ≤ take115_10 w i ∧ take115_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take115_10 w) = mass w / 2 := by
    norm_num [mass, take115_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 3 : ℝ) * (f1 w) + ((1 / 3 : ℝ) * (f5 w) + (1 / 3 : ℝ) * (f10 w))) + ((2 / 3 : ℝ) * (f13 w) + ((1 / 3 : ℝ) * (f16 w) + (1 / 6 : ℝ) * (f18 w)))) + (((1 / 6 : ℝ) * (f20 w) + ((-(cut88 w)) + (1 / 3 : ℝ) * ((-(cut107 w))))) + ((1 / 2 : ℝ) * ((-(cut117 w))) + ((1 / 3 : ℝ) * (w 0) + (1 / 48 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi11 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut116 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap11 : ∀ i, 0 ≤ take115_11 w i ∧ take115_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take115_11 w) = mass w / 2 := by
    norm_num [mass, take115_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ (((2 / 3 : ℝ) * (f4 w) + ((1 / 3 : ℝ) * (f13 w) + (1 / 3 : ℝ) * (f14 w))) + (((1 / 3 : ℝ) * (f20 w) + (1 / 3 : ℝ) * ((-(cut45 w)))) + ((1 / 3 : ℝ) * ((-(cut88 w))) + (1 / 3 : ℝ) * ((-(cut117 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi12 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut116 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap12 : ∀ i, 0 ≤ take115_12 w i ∧ take115_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take115_12 w) = mass w / 2 := by
    norm_num [mass, take115_12] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((263 / 1250 : ℝ) * (energy (take115_0 w)) + ((209 / 2500 : ℝ) * (energy (take115_1 w)) + (151 / 1250 : ℝ) * (energy (take115_2 w)))) + ((29 / 1000 : ℝ) * (energy (take115_3 w)) + ((67 / 10000 : ℝ) * (energy (take115_4 w)) + (93 / 400 : ℝ) * (energy (take115_5 w))))) + (((89 / 2500 : ℝ) * (energy (take115_6 w)) + ((203 / 2000 : ℝ) * (energy (take115_7 w)) + (511 / 10000 : ℝ) * (energy (take115_8 w)))) + (((27 / 1250 : ℝ) * (energy (take115_9 w)) + (937 / 10000 : ℝ) * (energy (take115_10 w))) + ((83 / 10000 : ℝ) * (energy (take115_11 w)) + (13 / 2500 : ℝ) * (energy (take115_12 w)))))) := by
    calc
      0 ≤ ((((((((1569 / 2500 : ℝ) * ((w 0) * (f2 w)) + (2097 / 5000 : ℝ) * ((w 0) * (f10 w))) + ((837 / 2000 : ℝ) * ((w 0) * (f20 w)) + ((1379 / 2500 : ℝ) * ((w 0) * ((-(cut88 w)))) + (1687 / 10000 : ℝ) * ((w 0) * ((-(cut117 w))))))) + (((2201 / 10000 : ℝ) * ((w 2) * (f7 w)) + (721 / 10000 : ℝ) * ((w 3) * (cut116 w))) + ((67 / 10000 : ℝ) * ((w 5) * (f2 w)) + ((269 / 10000 : ℝ) * ((w 5) * (f12 w)) + (67 / 10000 : ℝ) * ((w 5) * (f14 w)))))) + ((((67 / 5000 : ℝ) * ((w 5) * (f19 w)) + (67 / 5000 : ℝ) * ((w 5) * (f20 w))) + ((321 / 2500 : ℝ) * ((w 5) * ((-(cut107 w)))) + ((471 / 10000 : ℝ) * ((w 5) * (cut116 w)) + (67 / 5000 : ℝ) * ((w 5) * ((-(cut117 w))))))) + (((54 / 625 : ℝ) * ((w 12) * ((-(cut88 w)))) + (631 / 10000 : ℝ) * ((f0 w) * (cut116 w))) + ((67 / 5000 : ℝ) * ((f1 w) * (f4 w)) + ((259 / 2500 : ℝ) * ((f1 w) * (f7 w)) + (31 / 5000 : ℝ) * ((f1 w) * (f14 w))))))) + (((((69 / 1000 : ℝ) * ((f1 w) * (f20 w)) + (309 / 1250 : ℝ) * ((f2 w) * (f2 w))) + ((3237 / 5000 : ℝ) * ((f2 w) * (f5 w)) + ((543 / 2000 : ℝ) * ((f2 w) * (f7 w)) + (1291 / 5000 : ℝ) * ((f2 w) * (f10 w))))) + (((487 / 2000 : ℝ) * ((f2 w) * (f20 w)) + (4511 / 10000 : ℝ) * ((f2 w) * ((-(cut88 w))))) + ((923 / 10000 : ℝ) * ((f2 w) * (cut115 w)) + ((47 / 100 : ℝ) * ((f2 w) * (cut116 w)) + (79 / 1000 : ℝ) * ((f3 w) * (cut84 w)))))) + ((((197 / 1250 : ℝ) * ((f3 w) * ((-(cut107 w)))) + (1351 / 10000 : ℝ) * ((f4 w) * ((-(cut107 w))))) + ((81 / 10000 : ℝ) * ((f5 w) * (f6 w)) + ((119 / 5000 : ℝ) * ((f5 w) * (f13 w)) + (403 / 10000 : ℝ) * ((f5 w) * (f15 w))))) + (((4361 / 10000 : ℝ) * ((f5 w) * (f19 w)) + ((1399 / 10000 : ℝ) * ((f5 w) * (cut84 w)) + (241 / 10000 : ℝ) * ((f5 w) * ((-(cut88 w)))))) + ((203 / 5000 : ℝ) * ((f5 w) * ((-(cut107 w)))) + ((3 / 100 : ℝ) * ((f6 w) * (f20 w)) + (253 / 5000 : ℝ) * ((f7 w) * (f10 w)))))))) + ((((((509 / 5000 : ℝ) * ((f7 w) * (f14 w)) + (181 / 625 : ℝ) * ((f7 w) * (f19 w))) + ((707 / 5000 : ℝ) * ((f7 w) * ((-(cut107 w)))) + ((67 / 10000 : ℝ) * ((f8 w) * ((-(cut88 w)))) + (787 / 5000 : ℝ) * ((f10 w) * (f20 w))))) + (((79 / 10000 : ℝ) * ((f10 w) * ((-(cut107 w)))) + (1123 / 2500 : ℝ) * ((f10 w) * (cut116 w))) + ((29 / 500 : ℝ) * ((f12 w) * (f12 w)) + ((31 / 5000 : ℝ) * ((f13 w) * (f14 w)) + (173 / 1000 : ℝ) * ((f14 w) * ((-(cut88 w)))))))) + ((((19 / 2500 : ℝ) * ((f14 w) * ((-(cut117 w)))) + (23 / 10000 : ℝ) * ((f16 w) * (f16 w))) + ((339 / 5000 : ℝ) * ((f16 w) * (f20 w)) + ((13 / 100 : ℝ) * ((f16 w) * ((-(cut88 w)))) + (677 / 10000 : ℝ) * ((f16 w) * ((-(cut107 w))))))) + (((1661 / 10000 : ℝ) * ((f16 w) * ((-(cut117 w)))) + ((1 / 80 : ℝ) * ((f18 w) * ((-(cut88 w)))) + (2157 / 10000 : ℝ) * ((f18 w) * (cut116 w)))) + ((193 / 10000 : ℝ) * ((f18 w) * ((-(cut117 w)))) + ((2983 / 10000 : ℝ) * ((f19 w) * ((-(cut107 w)))) + (2733 / 10000 : ℝ) * ((f19 w) * (cut116 w))))))) + (((((3649 / 10000 : ℝ) * ((f20 w) * ((-(cut88 w)))) + (1079 / 5000 : ℝ) * ((f20 w) * ((-(cut107 w))))) + ((127 / 1250 : ℝ) * ((f20 w) * ((-(cut117 w)))) + ((2139 / 10000 : ℝ) * (((-(cut85 w))) * ((-(cut88 w)))) + (157 / 5000 : ℝ) * (((-(cut85 w))) * ((-(cut117 w))))))) + (((2669 / 10000 : ℝ) * (((-(cut88 w))) * (cut116 w)) + (1289 / 5000 : ℝ) * (((-(cut88 w))) * ((-(cut117 w))))) + ((121 / 1250 : ℝ) * (((-(cut107 w))) * (cut115 w)) + ((2053 / 10000 : ℝ) * (((-(cut107 w))) * (cut116 w)) + (1141 / 2500 : ℝ) * (((-(cut107 w))) * ((-(cut117 w)))))))) + ((((841 / 10000 : ℝ) * ((cut116 w) * (cut116 w)) + (87 / 400 : ℝ) * ((cut116 w) * ((-(cut117 w))))) + ((91 / 400 : ℝ) * (((-(cut117 w))) * ((-(cut117 w)))) + ((404221 / 640000 : ℝ) * (w 0 * w 0) + (549 / 320000 : ℝ) * (w 0 * w 1)))) + (((113 / 64000 : ℝ) * (w 0 * w 2) + ((533 / 320000 : ℝ) * (w 0 * w 3) + (509 / 320000 : ℝ) * (w 0 * w 4))) + ((533 / 320000 : ℝ) * (w 0 * w 5) + ((493 / 320000 : ℝ) * (w 0 * w 6) + (529 / 320000 : ℝ) * (w 0 * w 7)))))))) + (((((((501 / 320000 : ℝ) * (w 0 * w 8) + (561 / 320000 : ℝ) * (w 0 * w 9)) + ((497 / 320000 : ℝ) * (w 0 * w 10) + ((489 / 320000 : ℝ) * (w 0 * w 11) + (509 / 320000 : ℝ) * (w 0 * w 12)))) + (((589 / 640000 : ℝ) * (w 1 * w 1) + (541 / 320000 : ℝ) * (w 1 * w 2)) + ((541 / 320000 : ℝ) * (w 1 * w 3) + ((97 / 64000 : ℝ) * (w 1 * w 4) + (509 / 320000 : ℝ) * (w 1 * w 5))))) + ((((469 / 320000 : ℝ) * (w 1 * w 6) + (537 / 320000 : ℝ) * (w 1 * w 7)) + ((477 / 320000 : ℝ) * (w 1 * w 8) + ((569 / 320000 : ℝ) * (w 1 * w 9) + (473 / 320000 : ℝ) * (w 1 * w 10)))) + (((529 / 320000 : ℝ) * (w 1 * w 11) + (517 / 320000 : ℝ) * (w 1 * w 12)) + ((493 / 640000 : ℝ) * (w 2 * w 2) + ((493 / 320000 : ℝ) * (w 2 * w 3) + (533 / 320000 : ℝ) * (w 2 * w 4)))))) + (((((557 / 320000 : ℝ) * (w 2 * w 5) + (517 / 320000 : ℝ) * (w 2 * w 6)) + ((553 / 320000 : ℝ) * (w 2 * w 7) + ((493 / 320000 : ℝ) * (w 2 * w 8) + (521 / 320000 : ℝ) * (w 2 * w 9)))) + (((521 / 320000 : ℝ) * (w 2 * w 10) + (109 / 64000 : ℝ) * (w 2 * w 11)) + ((501 / 320000 : ℝ) * (w 2 * w 12) + ((493 / 640000 : ℝ) * (w 3 * w 3) + (533 / 320000 : ℝ) * (w 3 * w 4))))) + ((((122349 / 320000 : ℝ) * (w 3 * w 5) + (549 / 320000 : ℝ) * (w 3 * w 6)) + ((521 / 320000 : ℝ) * (w 3 * w 7) + ((21 / 12800 : ℝ) * (w 3 * w 8) + (521 / 320000 : ℝ) * (w 3 * w 9)))) + (((521 / 320000 : ℝ) * (w 3 * w 10) + ((109 / 64000 : ℝ) * (w 3 * w 11) + (469 / 320000 : ℝ) * (w 3 * w 12))) + ((509 / 640000 : ℝ) * (w 4 * w 4) + ((501 / 320000 : ℝ) * (w 4 * w 5) + (21 / 12800 : ℝ) * (w 4 * w 6))))))) + ((((((497 / 320000 : ℝ) * (w 4 * w 7) + (533 / 320000 : ℝ) * (w 4 * w 8)) + ((497 / 320000 : ℝ) * (w 4 * w 9) + ((497 / 320000 : ℝ) * (w 4 * w 10) + (521 / 320000 : ℝ) * (w 4 * w 11)))) + (((541 / 320000 : ℝ) * (w 4 * w 12) + (493 / 640000 : ℝ) * (w 5 * w 5)) + ((517 / 320000 : ℝ) * (w 5 * w 6) + ((489 / 320000 : ℝ) * (w 5 * w 7) + (21 / 12800 : ℝ) * (w 5 * w 8))))) + ((((521 / 320000 : ℝ) * (w 5 * w 9) + (489 / 320000 : ℝ) * (w 5 * w 10)) + ((481 / 320000 : ℝ) * (w 5 * w 11) + ((501 / 320000 : ℝ) * (w 5 * w 12) + (541 / 640000 : ℝ) * (w 6 * w 6)))) + (((513 / 320000 : ℝ) * (w 6 * w 7) + ((517 / 320000 : ℝ) * (w 6 * w 8) + (513 / 320000 : ℝ) * (w 6 * w 9))) + ((513 / 320000 : ℝ) * (w 6 * w 10) + ((473 / 320000 : ℝ) * (w 6 * w 11) + (21 / 12800 : ℝ) * (w 6 * w 12)))))) + (((((421 / 640000 : ℝ) * (w 7 * w 7) + (117 / 64000 : ℝ) * (w 7 * w 8)) + ((97 / 64000 : ℝ) * (w 7 * w 9) + ((97 / 64000 : ℝ) * (w 7 * w 10) + (477 / 320000 : ℝ) * (w 7 * w 11)))) + (((593 / 320000 : ℝ) * (w 7 * w 12) + (493 / 640000 : ℝ) * (w 8 * w 8)) + ((553 / 320000 : ℝ) * (w 8 * w 9) + ((521 / 320000 : ℝ) * (w 8 * w 10) + (109 / 64000 : ℝ) * (w 8 * w 11))))) + ((((469 / 320000 : ℝ) * (w 8 * w 12) + (97 / 128000 : ℝ) * (w 9 * w 9)) + ((517 / 320000 : ℝ) * (w 9 * w 10) + ((541 / 320000 : ℝ) * (w 9 * w 11) + (497 / 320000 : ℝ) * (w 9 * w 12)))) + (((549 / 640000 : ℝ) * (w 10 * w 10) + ((509 / 320000 : ℝ) * (w 10 * w 11) + (561 / 320000 : ℝ) * (w 10 * w 12))) + ((533 / 640000 : ℝ) * (w 11 * w 11) + ((521 / 320000 : ℝ) * (w 11 * w 12) + (509 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (mul_nonneg (by norm_num) (mul_nonneg h0 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h20)) (mul_nonneg (by norm_num) (mul_nonneg h3 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (mul_nonneg (by norm_num) (mul_nonneg h5 h27)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h32)) (mul_nonneg (by norm_num) (mul_nonneg h5 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h42)) (mul_nonneg (by norm_num) (mul_nonneg h5 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h39)) (mul_nonneg (by norm_num) (mul_nonneg h13 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h20)) (mul_nonneg (by norm_num) (mul_nonneg h14 h27))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h42)) (mul_nonneg (by norm_num) (mul_nonneg h16 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h40)) (mul_nonneg (by norm_num) (mul_nonneg h17 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h26)) (mul_nonneg (by norm_num) (mul_nonneg h18 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h37)) (mul_nonneg (by norm_num) (mul_nonneg h18 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h23)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h27)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (mul_nonneg (by norm_num) (mul_nonneg h27 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h43)) (mul_nonneg (by norm_num) (mul_nonneg h29 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h39)) (mul_nonneg (by norm_num) (mul_nonneg h29 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h39)) (mul_nonneg (by norm_num) (mul_nonneg h31 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h39)) (mul_nonneg (by norm_num) (mul_nonneg h38 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h42)) (mul_nonneg (by norm_num) (mul_nonneg h39 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h42)) (mul_nonneg (by norm_num) (mul_nonneg h40 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h42)) (mul_nonneg (by norm_num) (mul_nonneg h42 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h43 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117, take115_0, take115_1, take115_2, take115_3, take115_4, take115_5, take115_6, take115_7, take115_8, take115_9, take115_10, take115_11, take115_12] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take115_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take115_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take115_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take115_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take115_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take115_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take115_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take115_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take115_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take115_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take115_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take115_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take115_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12]
#print axioms cell115
end E128Session82f0.QFull
