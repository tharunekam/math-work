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

def take104_0 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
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
  | _ => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 9)))

def take104_1 (w : W) : W := fun i => match i.val with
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

def take104_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => 0
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 1 + w 3) + (w 9 + w 11))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take104_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => 0
  | 3 => mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take104_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 3 + w 7) + (w 9 + w 11))
  | 2 => 0
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take104_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 6 + w 7) + (w 9 + w 11))
  | 5 => 0
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take104_6 (w : W) : W := fun i => match i.val with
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

def take104_7 (w : W) : W := fun i => match i.val with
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

def take104_8 (w : W) : W := fun i => match i.val with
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

def take104_9 (w : W) : W := fun i => match i.val with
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

def take104_10 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take104_11 (w : W) : W := fun i => match i.val with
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

def take104_12 (w : W) : W := fun i => match i.val with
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

def take104_13 (w : W) : W := fun i => match i.val with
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

def take104_14 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take104_15 (w : W) : W := fun i => match i.val with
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

def take104_16 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => w 2
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take104_17 (w : W) : W := fun i => match i.val with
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

theorem cell104 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (_h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ (-(cut92 w)))
    (h43 : 0 ≤ (-(cut101 w)))
    (_h44 : 0 ≤ (-(cut102 w)))
    (_h45 : 0 ≤ cut103 w)
    (h46 : 0 ≤ (-(cut104 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 9))) := by
    calc
      0 ≤ ((f1 w + (f2 w + f7 w)) + (f10 w + ((-(cut101 w)) + (-(cut104 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 9)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap0 : ∀ i, 0 ≤ take104_0 w i ∧ take104_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take104_0 w) = mass w / 2 := by
    norm_num [mass, take104_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap1 : ∀ i, 0 ≤ take104_1 w i ∧ take104_1 w i ≤ w i := by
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
  have mass1 : mass (take104_1 w) = mass w / 2 := by
    norm_num [mass, take104_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 1 + w 3) + (w 9 + w 11)) := by
    calc
      0 ≤ ((f2 w + (f8 w + 2 * (f10 w))) + ((-(cut92 w)) + ((-(cut104 w)) + 2 * (w 0)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 1 + w 3) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap2 : ∀ i, 0 ≤ take104_2 w i ∧ take104_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take104_2 w) = mass w / 2 := by
    norm_num [mass, take104_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 1 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + (f10 w + (1 / 2 : ℝ) * (f14 w))) + (((1 / 2 : ℝ) * (cut88 w) + (1 / 2 : ℝ) * ((-(cut89 w)))) + ((1 / 2 : ℝ) * ((-(cut104 w))) + (1 / 2 : ℝ) * (w 0)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap3 : ∀ i, 0 ≤ take104_3 w i ∧ take104_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass3 : mass (take104_3 w) = mass w / 2 := by
    norm_num [mass, take104_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 3 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ ((f2 w + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f8 w))) + (((1 / 2 : ℝ) * (f20 w) + (1 / 2 : ℝ) * ((-(cut92 w)))) + ((1 / 2 : ℝ) * (cut103 w) + (1 / 2 : ℝ) * (w 2)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi4 : 0 ≤ w 1 - (mass w / 2 - ((w 3 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap4 : ∀ i, 0 ≤ take104_4 w i ∧ take104_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take104_4 w) = mass w / 2 := by
    norm_num [mass, take104_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 6 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ ((f2 w + (f8 w + f10 w)) + (f19 w + (cut88 w + (-(cut104 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 6 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut92 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap5 : ∀ i, 0 ≤ take104_5 w i ∧ take104_5 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take104_5 w) = mass w / 2 := by
    norm_num [mass, take104_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap6 : ∀ i, 0 ≤ take104_6 w i ∧ take104_6 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass6 : mass (take104_6 w) = mass w / 2 := by
    norm_num [mass, take104_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut104 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap7 : ∀ i, 0 ≤ take104_7 w i ∧ take104_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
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
  have mass7 : mass (take104_7 w) = mass w / 2 := by
    norm_num [mass, take104_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi8 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap8 : ∀ i, 0 ≤ take104_8 w i ∧ take104_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass8 : mass (take104_8 w) = mass w / 2 := by
    norm_num [mass, take104_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi9 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap9 : ∀ i, 0 ≤ take104_9 w i ∧ take104_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass9 : mass (take104_9 w) = mass w / 2 := by
    norm_num [mass, take104_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f7 w + f10 w)) + (f13 w + ((-(cut101 w)) + (-(cut104 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi10 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap10 : ∀ i, 0 ≤ take104_10 w i ∧ take104_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take104_10 w) = mass w / 2 := by
    norm_num [mass, take104_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi11 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap11 : ∀ i, 0 ≤ take104_11 w i ∧ take104_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take104_11 w) = mass w / 2 := by
    norm_num [mass, take104_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi12 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap12 : ∀ i, 0 ≤ take104_12 w i ∧ take104_12 w i ≤ w i := by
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
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take104_12 w) = mass w / 2 := by
    norm_num [mass, take104_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut104 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi13 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap13 : ∀ i, 0 ≤ take104_13 w i ∧ take104_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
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
  have mass13 : mass (take104_13 w) = mass w / 2 := by
    norm_num [mass, take104_13] ; ring
  have lo14 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut104 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi14 : 0 ≤ w 8 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((1 / 4 : ℝ) * (f1 w) + (1 / 4 : ℝ) * (f2 w)) + ((1 / 4 : ℝ) * (f6 w) + ((1 / 4 : ℝ) * (f8 w) + f10 w))) + (((1 / 4 : ℝ) * (f16 w) + (1 / 2 : ℝ) * (cut88 w)) + ((1 / 4 : ℝ) * ((-(cut92 w))) + ((1 / 2 : ℝ) * ((-(cut101 w))) + (1 / 32 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap14 : ∀ i, 0 ≤ take104_14 w i ∧ take104_14 w i ≤ w i := by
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
    · exact ⟨lo14, sub_nonneg.mp hi14⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass14 : mass (take104_14 w) = mass w / 2 := by
    norm_num [mass, take104_14] ; ring
  have lo15 : 0 ≤ mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi15 : 0 ≤ w 1 - (mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((3 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f8 w)) + (f9 w + (f10 w + (1 / 2 : ℝ) * (f20 w)))) + (((1 / 2 : ℝ) * (cut88 w) + (-(cut92 w))) + ((-(cut104 w)) + ((1 / 2 : ℝ) * (w 2) + (1 / 2 : ℝ) * (w 5))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap15 : ∀ i, 0 ≤ take104_15 w i ∧ take104_15 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo15, sub_nonneg.mp hi15⟩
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
  have mass15 : mass (take104_15 w) = mass w / 2 := by
    norm_num [mass, take104_15] ; ring
  have lo16 : 0 ≤ mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi16 : 0 ≤ w 7 - (mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f8 w + 2 * (f10 w))) + ((-(cut92 w)) + ((-(cut104 w)) + 2 * (w 0)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap16 : ∀ i, 0 ≤ take104_16 w i ∧ take104_16 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo16, sub_nonneg.mp hi16⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass16 : mass (take104_16 w) = mass w / 2 := by
    norm_num [mass, take104_16] ; ring
  have lo17 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have hi17 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f18 w + ((-(cut89 w)) + (-(cut92 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104] ; ring
  have cap17 : ∀ i, 0 ≤ take104_17 w i ∧ take104_17 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo17, sub_nonneg.mp hi17⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass17 : mass (take104_17 w) = mass w / 2 := by
    norm_num [mass, take104_17] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((((547 / 10000 : ℝ) * (energy (take104_0 w)) + (529 / 10000 : ℝ) * (energy (take104_1 w))) + ((7 / 250 : ℝ) * (energy (take104_2 w)) + (217 / 2000 : ℝ) * (energy (take104_3 w)))) + (((1 / 2000 : ℝ) * (energy (take104_4 w)) + (217 / 10000 : ℝ) * (energy (take104_5 w))) + ((159 / 2500 : ℝ) * (energy (take104_6 w)) + ((397 / 5000 : ℝ) * (energy (take104_7 w)) + (1261 / 10000 : ℝ) * (energy (take104_8 w)))))) + ((((17 / 10000 : ℝ) * (energy (take104_9 w)) + (993 / 10000 : ℝ) * (energy (take104_10 w))) + ((673 / 10000 : ℝ) * (energy (take104_11 w)) + (7 / 500 : ℝ) * (energy (take104_12 w)))) + (((631 / 5000 : ℝ) * (energy (take104_13 w)) + (481 / 10000 : ℝ) * (energy (take104_14 w))) + ((57 / 1250 : ℝ) * (energy (take104_15 w)) + ((177 / 10000 : ℝ) * (energy (take104_16 w)) + (447 / 10000 : ℝ) * (energy (take104_17 w))))))) := by
    calc
      0 ≤ ((((((((2177 / 10000 : ℝ) * ((w 0) * (f2 w)) + (237 / 10000 : ℝ) * ((w 0) * (f9 w))) + ((627 / 5000 : ℝ) * ((w 0) * ((-(cut91 w)))) + ((93 / 625 : ℝ) * ((w 3) * (f2 w)) + (413 / 2500 : ℝ) * ((w 5) * (f10 w))))) + (((161 / 5000 : ℝ) * ((w 5) * (f20 w)) + (211 / 10000 : ℝ) * ((w 5) * (cut84 w))) + ((49 / 625 : ℝ) * ((w 5) * (cut88 w)) + ((161 / 5000 : ℝ) * ((w 5) * ((-(cut92 w)))) + (2257 / 10000 : ℝ) * ((w 5) * ((-(cut101 w)))))))) + ((((2331 / 10000 : ℝ) * ((w 9) * (f2 w)) + (973 / 5000 : ℝ) * ((w 10) * (f10 w))) + ((383 / 5000 : ℝ) * ((f1 w) * (f2 w)) + ((543 / 10000 : ℝ) * ((f1 w) * (f14 w)) + (21 / 1000 : ℝ) * ((f1 w) * (f15 w))))) + (((2099 / 10000 : ℝ) * ((f1 w) * (f19 w)) + (559 / 10000 : ℝ) * ((f1 w) * (f20 w))) + ((141 / 10000 : ℝ) * ((f1 w) * ((-(cut104 w)))) + ((121 / 1000 : ℝ) * ((f2 w) * (f3 w)) + (701 / 5000 : ℝ) * ((f2 w) * (f4 w))))))) + (((((311 / 2500 : ℝ) * ((f2 w) * (f8 w)) + (999 / 5000 : ℝ) * ((f2 w) * (f15 w))) + ((621 / 5000 : ℝ) * ((f2 w) * (f19 w)) + ((137 / 2000 : ℝ) * ((f2 w) * ((-(cut45 w)))) + (661 / 10000 : ℝ) * ((f2 w) * ((-(cut76 w))))))) + (((19 / 250 : ℝ) * ((f2 w) * ((-(cut89 w)))) + (101 / 5000 : ℝ) * ((f2 w) * ((-(cut101 w))))) + ((33 / 400 : ℝ) * ((f3 w) * (f19 w)) + ((21 / 250 : ℝ) * ((f5 w) * (f19 w)) + (67 / 2000 : ℝ) * ((f5 w) * (f20 w)))))) + ((((43 / 625 : ℝ) * ((f5 w) * ((-(cut104 w)))) + (1453 / 10000 : ℝ) * ((f6 w) * (cut88 w))) + ((2557 / 10000 : ℝ) * ((f6 w) * ((-(cut101 w)))) + ((2517 / 10000 : ℝ) * ((f6 w) * ((-(cut104 w)))) + (127 / 2000 : ℝ) * ((f7 w) * (f8 w))))) + (((93 / 5000 : ℝ) * ((f7 w) * (f9 w)) + (27 / 2500 : ℝ) * ((f7 w) * (f13 w))) + ((277 / 5000 : ℝ) * ((f7 w) * (f15 w)) + ((1193 / 2000 : ℝ) * ((f7 w) * (f19 w)) + (307 / 10000 : ℝ) * ((f7 w) * ((-(cut91 w)))))))))) + ((((((1437 / 5000 : ℝ) * ((f8 w) * (f14 w)) + (793 / 2500 : ℝ) * ((f8 w) * (cut88 w))) + ((377 / 2000 : ℝ) * ((f8 w) * ((-(cut89 w)))) + ((147 / 2000 : ℝ) * ((f9 w) * (f9 w)) + (2197 / 10000 : ℝ) * ((f9 w) * ((-(cut104 w))))))) + (((329 / 5000 : ℝ) * ((f10 w) * (f15 w)) + (1039 / 5000 : ℝ) * ((f10 w) * (f19 w))) + ((229 / 1000 : ℝ) * ((f10 w) * (cut88 w)) + ((203 / 5000 : ℝ) * ((f13 w) * (f13 w)) + (479 / 10000 : ℝ) * ((f13 w) * (f14 w)))))) + ((((433 / 10000 : ℝ) * ((f13 w) * ((-(cut91 w)))) + (1681 / 10000 : ℝ) * ((f13 w) * ((-(cut104 w))))) + ((31 / 2500 : ℝ) * ((f14 w) * (f16 w)) + ((433 / 2500 : ℝ) * ((f14 w) * ((-(cut92 w)))) + (99 / 10000 : ℝ) * ((f15 w) * ((-(cut92 w))))))) + (((1229 / 10000 : ℝ) * ((f15 w) * ((-(cut101 w)))) + (2547 / 10000 : ℝ) * ((f15 w) * ((-(cut104 w))))) + ((399 / 5000 : ℝ) * ((f16 w) * (f19 w)) + ((47 / 10000 : ℝ) * ((f16 w) * (cut88 w)) + (3219 / 10000 : ℝ) * ((f19 w) * ((-(cut101 w))))))))) + (((((1477 / 5000 : ℝ) * ((f19 w) * ((-(cut104 w)))) + (83 / 625 : ℝ) * ((cut84 w) * ((-(cut101 w))))) + ((409 / 2000 : ℝ) * ((cut88 w) * ((-(cut92 w)))) + ((569 / 10000 : ℝ) * ((cut88 w) * ((-(cut101 w)))) + (949 / 10000 : ℝ) * (((-(cut89 w))) * ((-(cut89 w))))))) + (((79 / 1250 : ℝ) * (((-(cut89 w))) * ((-(cut92 w)))) + (53 / 1250 : ℝ) * (((-(cut89 w))) * ((-(cut104 w))))) + ((421 / 10000 : ℝ) * (((-(cut92 w))) * ((-(cut92 w)))) + ((637 / 10000 : ℝ) * (((-(cut92 w))) * ((-(cut104 w)))) + (847 / 5000 : ℝ) * (((-(cut101 w))) * ((-(cut101 w)))))))) + ((((1443 / 10000 : ℝ) * (((-(cut101 w))) * ((-(cut104 w)))) + (141 / 10000 : ℝ) * (((-(cut104 w))) * ((-(cut104 w))))) + ((98389 / 640000 : ℝ) * (w 0 * w 0) + ((113 / 320000 : ℝ) * (w 0 * w 1) + (69 / 320000 : ℝ) * (w 0 * w 2)))) + (((109 / 320000 : ℝ) * (w 0 * w 3) + ((17 / 64000 : ℝ) * (w 0 * w 4) + (69 / 320000 : ℝ) * (w 0 * w 5))) + ((41 / 320000 : ℝ) * (w 0 * w 6) + ((69 / 320000 : ℝ) * (w 0 * w 7) + (9 / 64000 : ℝ) * (w 0 * w 8)))))))) + (((((((73 / 320000 : ℝ) * (w 0 * w 9) + (49 / 320000 : ℝ) * (w 0 * w 10)) + ((101 / 320000 : ℝ) * (w 0 * w 11) + ((49 / 320000 : ℝ) * (w 0 * w 12) + (141 / 640000 : ℝ) * (w 1 * w 1)))) + (((33 / 320000 : ℝ) * (w 1 * w 2) + (41 / 320000 : ℝ) * (w 1 * w 3)) + ((81 / 320000 : ℝ) * (w 1 * w 4) + ((33 / 320000 : ℝ) * (w 1 * w 5) + (1 / 64000 : ℝ) * (w 1 * w 6))))) + ((((13 / 64000 : ℝ) * (w 1 * w 7) + (73 / 320000 : ℝ) * (w 1 * w 8)) + ((101 / 320000 : ℝ) * (w 1 * w 9) + ((13 / 320000 : ℝ) * (w 1 * w 10) + (97 / 320000 : ℝ) * (w 1 * w 11)))) + (((9 / 64000 : ℝ) * (w 1 * w 12) + (53 / 640000 : ℝ) * (w 2 * w 2)) + ((29 / 320000 : ℝ) * (w 2 * w 3) + ((69 / 320000 : ℝ) * (w 2 * w 4) + (17 / 64000 : ℝ) * (w 2 * w 5)))))) + (((((57 / 320000 : ℝ) * (w 2 * w 6) + (17 / 64000 : ℝ) * (w 2 * w 7)) + ((93 / 320000 : ℝ) * (w 2 * w 8) + ((1 / 12800 : ℝ) * (w 2 * w 9) + (13 / 64000 : ℝ) * (w 2 * w 10)))) + (((53 / 320000 : ℝ) * (w 2 * w 11) + (13 / 64000 : ℝ) * (w 2 * w 12)) + ((69 / 640000 : ℝ) * (w 3 * w 3) + ((109 / 320000 : ℝ) * (w 3 * w 4) + (29 / 320000 : ℝ) * (w 3 * w 5))))) + ((((33 / 320000 : ℝ) * (w 3 * w 6) + (93 / 320000 : ℝ) * (w 3 * w 7)) + ((69 / 320000 : ℝ) * (w 3 * w 8) + ((13 / 64000 : ℝ) * (w 3 * w 9) + (73 / 320000 : ℝ) * (w 3 * w 10)))) + (((61 / 320000 : ℝ) * (w 3 * w 11) + ((41 / 320000 : ℝ) * (w 3 * w 12) + (17 / 128000 : ℝ) * (w 4 * w 4))) + ((69 / 320000 : ℝ) * (w 4 * w 5) + ((73 / 320000 : ℝ) * (w 4 * w 6) + (101 / 320000 : ℝ) * (w 4 * w 7))))))) + ((((((9 / 64000 : ℝ) * (w 4 * w 8) + (41 / 320000 : ℝ) * (w 4 * w 9)) + ((81 / 320000 : ℝ) * (w 4 * w 10) + ((1 / 64000 : ℝ) * (w 4 * w 11) + (81 / 320000 : ℝ) * (w 4 * w 12)))) + (((53 / 640000 : ℝ) * (w 5 * w 5) + (89 / 320000 : ℝ) * (w 5 * w 6)) + ((17 / 64000 : ℝ) * (w 5 * w 7) + ((29 / 320000 : ℝ) * (w 5 * w 8) + (89 / 320000 : ℝ) * (w 5 * w 9))))) + ((((33 / 320000 : ℝ) * (w 5 * w 10) + (17 / 64000 : ℝ) * (w 5 * w 11)) + ((33 / 320000 : ℝ) * (w 5 * w 12) + ((1 / 5120 : ℝ) * (w 6 * w 6) + (89 / 320000 : ℝ) * (w 6 * w 7)))) + (((13 / 64000 : ℝ) * (w 6 * w 8) + (29 / 320000 : ℝ) * (w 6 * w 9)) + ((69 / 320000 : ℝ) * (w 6 * w 10) + ((89 / 320000 : ℝ) * (w 6 * w 11) + (37 / 320000 : ℝ) * (w 6 * w 12)))))) + (((((53 / 640000 : ℝ) * (w 7 * w 7) + (61 / 320000 : ℝ) * (w 7 * w 8)) + ((57 / 320000 : ℝ) * (w 7 * w 9) + ((97 / 320000 : ℝ) * (w 7 * w 10) + (21 / 320000 : ℝ) * (w 7 * w 11)))) + (((97 / 320000 : ℝ) * (w 7 * w 12) + (69 / 640000 : ℝ) * (w 8 * w 8)) + ((33 / 320000 : ℝ) * (w 8 * w 9) + ((41 / 320000 : ℝ) * (w 8 * w 10) + (93 / 320000 : ℝ) * (w 8 * w 11))))) + ((((73 / 320000 : ℝ) * (w 8 * w 12) + (61 / 640000 : ℝ) * (w 9 * w 9)) + ((69 / 320000 : ℝ) * (w 9 * w 10) + ((89 / 320000 : ℝ) * (w 9 * w 11) + (101 / 320000 : ℝ) * (w 9 * w 12)))) + (((77 / 640000 : ℝ) * (w 10 * w 10) + ((13 / 64000 : ℝ) * (w 10 * w 11) + (77 / 320000 : ℝ) * (w 10 * w 12))) + ((117 / 640000 : ℝ) * (w 11 * w 11) + ((13 / 64000 : ℝ) * (w 11 * w 12) + (13 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h15)) (mul_nonneg (by norm_num) (mul_nonneg h5 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h33)) (mul_nonneg (by norm_num) (mul_nonneg h5 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h42)) (mul_nonneg (by norm_num) (mul_nonneg h5 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h15)) (mul_nonneg (by norm_num) (mul_nonneg h10 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (mul_nonneg (by norm_num) (mul_nonneg h14 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h46)) (mul_nonneg (by norm_num) (mul_nonneg h19 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h46)) (mul_nonneg (by norm_num) (mul_nonneg h20 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h22)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h41)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h27)) (mul_nonneg (by norm_num) (mul_nonneg h21 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h22)) (mul_nonneg (by norm_num) (mul_nonneg h22 h46))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h28)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h26)) (mul_nonneg (by norm_num) (mul_nonneg h26 h27)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h41)) (mul_nonneg (by norm_num) (mul_nonneg h26 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h42)) (mul_nonneg (by norm_num) (mul_nonneg h28 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h43)) (mul_nonneg (by norm_num) (mul_nonneg h28 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h39)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h46)) (mul_nonneg (by norm_num) (mul_nonneg h37 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h43)) (mul_nonneg (by norm_num) (mul_nonneg h40 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h42)) (mul_nonneg (by norm_num) (mul_nonneg h40 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h46)) (mul_nonneg (by norm_num) (mul_nonneg h43 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h43 h46)) (mul_nonneg (by norm_num) (mul_nonneg h46 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, take104_0, take104_1, take104_2, take104_3, take104_4, take104_5, take104_6, take104_7, take104_8, take104_9, take104_10, take104_11, take104_12, take104_13, take104_14, take104_15, take104_16, take104_17] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take104_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take104_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take104_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take104_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take104_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take104_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take104_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take104_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take104_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take104_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take104_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take104_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take104_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take104_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  have bad14 : (mass w)^2 / 25 < energy (take104_14 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap14, mass14, h⟩)
  have bad15 : (mass w)^2 / 25 < energy (take104_15 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap15, mass15, h⟩)
  have bad16 : (mass w)^2 / 25 < energy (take104_16 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap16, mass16, h⟩)
  have bad17 : (mass w)^2 / 25 < energy (take104_17 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap17, mass17, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14, bad15, bad16, bad17]
#print axioms cell104
end E128Session82f0.QFull
