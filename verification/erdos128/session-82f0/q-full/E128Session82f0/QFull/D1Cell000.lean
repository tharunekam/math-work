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

def take000_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take000_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10)))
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

def take000_2 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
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
  | _ => 0

def take000_3 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take000_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take000_5 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))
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
  | _ => w 12

def take000_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

theorem cell000 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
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
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ cut1 w)
    (h36 : 0 ≤ cut2 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f0 w) + (1 / 2 : ℝ) * (f2 w)) + ((1 / 2 : ℝ) * (f3 w) + ((1 / 2 : ℝ) * (f4 w) + (1 / 2 : ℝ) * (f10 w)))) + (((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (f15 w)) + ((1 / 2 : ℝ) * (f16 w) + (cut2 w + (1 / 2 : ℝ) * (w 4))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have hi0 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have cap0 : ∀ i, 0 ≤ take000_0 w i ∧ take000_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take000_0 w) = mass w / 2 := by
    norm_num [mass, take000_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((((1 / 5 : ℝ) * (f0 w) + (1 / 5 : ℝ) * (f1 w)) + ((3 / 5 : ℝ) * (f2 w) + ((3 / 5 : ℝ) * (f4 w) + (1 / 5 : ℝ) * (f5 w)))) + (((2 / 5 : ℝ) * (f10 w) + ((1 / 5 : ℝ) * (f14 w) + (1 / 5 : ℝ) * (f15 w))) + ((3 / 5 : ℝ) * (f17 w) + ((3 / 5 : ℝ) * (cut2 w) + (3 / 5 : ℝ) * (w 4))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have cap1 : ∀ i, 0 ≤ take000_1 w i ∧ take000_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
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
  have mass1 : mass (take000_1 w) = mass w / 2 := by
    norm_num [mass, take000_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (cut2 w + (w 4 + w 9)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have hi2 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f0 w + (f2 w + f13 w)) + (f17 w + (cut0 w + cut2 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have cap2 : ∀ i, 0 ≤ take000_2 w i ∧ take000_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take000_2 w) = mass w / 2 := by
    norm_num [mass, take000_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f3 w) + ((1 / 2 : ℝ) * (f4 w) + (1 / 2 : ℝ) * (f9 w))) + ((1 / 2 : ℝ) * (f12 w) + ((1 / 2 : ℝ) * (cut0 w) + cut2 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have hi3 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f0 w) + (1 / 2 : ℝ) * (f2 w)) + ((1 / 2 : ℝ) * (f10 w) + (3 / 2 : ℝ) * (f13 w))) + (((1 / 2 : ℝ) * (f15 w) + (1 / 2 : ℝ) * (f17 w)) + (cut2 w + (1 / 2 : ℝ) * (w 4)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have cap3 : ∀ i, 0 ≤ take000_3 w i ∧ take000_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take000_3 w) = mass w / 2 := by
    norm_num [mass, take000_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f0 w) + (1 / 2 : ℝ) * (f2 w)) + ((1 / 2 : ℝ) * (f10 w) + f12 w)) + (((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (f15 w)) + ((1 / 2 : ℝ) * (f17 w) + (cut2 w + (1 / 2 : ℝ) * (w 4))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ (cut2 w + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have cap4 : ∀ i, 0 ≤ take000_4 w i ∧ take000_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take000_4 w) = mass w / 2 := by
    norm_num [mass, take000_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f1 w + (f2 w + f12 w)) + (f17 w + (cut0 w + cut2 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f3 w) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f7 w))) + ((1 / 2 : ℝ) * (f19 w) + ((1 / 2 : ℝ) * (cut2 w) + (1 / 2 : ℝ) * (w 4)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have cap5 : ∀ i, 0 ≤ take000_5 w i ∧ take000_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take000_5 w) = mass w / 2 := by
    norm_num [mass, take000_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have hi6 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2] ; ring
  have cap6 : ∀ i, 0 ≤ take000_6 w i ∧ take000_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take000_6 w) = mass w / 2 := by
    norm_num [mass, take000_6] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((51 / 1000 : ℝ) * (energy (take000_0 w)) + ((29 / 250 : ℝ) * (energy (take000_1 w)) + (13 / 200 : ℝ) * (energy (take000_2 w)))) + (((11 / 1000 : ℝ) * (energy (take000_3 w)) + (413 / 1000 : ℝ) * (energy (take000_4 w))) + ((29 / 250 : ℝ) * (energy (take000_5 w)) + (57 / 250 : ℝ) * (energy (take000_6 w))))) := by
    calc
      0 ≤ ((((((((87 / 250 : ℝ) * ((w 1) * (f0 w)) + (59 / 1000 : ℝ) * ((w 1) * (f6 w))) + ((47 / 500 : ℝ) * ((w 2) * (f8 w)) + ((63 / 500 : ℝ) * ((w 2) * (cut2 w)) + (267 / 1000 : ℝ) * ((w 3) * (cut2 w))))) + (((301 / 500 : ℝ) * ((w 4) * (f4 w)) + (3 / 8 : ℝ) * ((w 4) * (f5 w))) + ((7 / 1000 : ℝ) * ((w 4) * (f8 w)) + ((119 / 500 : ℝ) * ((w 4) * (f9 w)) + (1 / 25 : ℝ) * ((w 4) * (f15 w)))))) + ((((23 / 200 : ℝ) * ((w 4) * (f16 w)) + (37 / 1000 : ℝ) * ((w 4) * (f19 w))) + ((2 / 25 : ℝ) * ((w 6) * (f4 w)) + ((3 / 40 : ℝ) * ((w 6) * (f17 w)) + (29 / 1000 : ℝ) * ((w 7) * (f8 w))))) + (((123 / 1000 : ℝ) * ((w 7) * (f17 w)) + ((21 / 100 : ℝ) * ((w 8) * (f12 w)) + (117 / 1000 : ℝ) * ((w 8) * (cut2 w)))) + ((12 / 125 : ℝ) * ((w 10) * (f8 w)) + ((91 / 500 : ℝ) * ((w 10) * (f10 w)) + (259 / 1000 : ℝ) * ((w 11) * (f17 w))))))) + (((((77 / 1000 : ℝ) * ((f0 w) * (f2 w)) + (137 / 500 : ℝ) * ((f0 w) * (f8 w))) + ((133 / 500 : ℝ) * ((f0 w) * (f10 w)) + ((17 / 250 : ℝ) * ((f0 w) * (f12 w)) + (59 / 200 : ℝ) * ((f0 w) * (cut2 w))))) + (((219 / 500 : ℝ) * ((f1 w) * (f2 w)) + ((117 / 1000 : ℝ) * ((f1 w) * (f7 w)) + (23 / 250 : ℝ) * ((f1 w) * (f10 w)))) + ((221 / 1000 : ℝ) * ((f1 w) * (f17 w)) + ((1 / 125 : ℝ) * ((f1 w) * (cut0 w)) + (17 / 50 : ℝ) * ((f2 w) * (f2 w)))))) + ((((59 / 100 : ℝ) * ((f2 w) * (f4 w)) + (113 / 500 : ℝ) * ((f2 w) * (f5 w))) + ((171 / 1000 : ℝ) * ((f2 w) * (f6 w)) + ((123 / 250 : ℝ) * ((f2 w) * (f8 w)) + (79 / 1000 : ℝ) * ((f2 w) * (f9 w))))) + (((127 / 1000 : ℝ) * ((f2 w) * (f16 w)) + ((8 / 25 : ℝ) * ((f2 w) * (f17 w)) + (139 / 500 : ℝ) * ((f2 w) * (f19 w)))) + ((17 / 250 : ℝ) * ((f2 w) * (cut2 w)) + ((47 / 200 : ℝ) * ((f3 w) * (cut2 w)) + (11 / 250 : ℝ) * ((f4 w) * (f6 w)))))))) + ((((((171 / 500 : ℝ) * ((f4 w) * (f10 w)) + (43 / 40 : ℝ) * ((f4 w) * (f12 w))) + ((7 / 50 : ℝ) * ((f4 w) * (f13 w)) + ((831 / 1000 : ℝ) * ((f4 w) * (f17 w)) + (303 / 500 : ℝ) * ((f4 w) * (cut0 w))))) + (((167 / 1000 : ℝ) * ((f4 w) * (cut1 w)) + (1329 / 1000 : ℝ) * ((f4 w) * (cut2 w))) + ((8 / 25 : ℝ) * ((f5 w) * (f17 w)) + ((7 / 200 : ℝ) * ((f6 w) * (f6 w)) + (7 / 200 : ℝ) * ((f6 w) * (f7 w)))))) + ((((7 / 1000 : ℝ) * ((f6 w) * (f8 w)) + (59 / 1000 : ℝ) * ((f6 w) * (f13 w))) + ((1 / 10 : ℝ) * ((f6 w) * (f16 w)) + ((7 / 200 : ℝ) * ((f6 w) * (cut0 w)) + (33 / 200 : ℝ) * ((f7 w) * (f13 w))))) + (((13 / 200 : ℝ) * ((f7 w) * (f16 w)) + ((3 / 40 : ℝ) * ((f8 w) * (f13 w)) + (54 / 125 : ℝ) * ((f8 w) * (f17 w)))) + ((21 / 125 : ℝ) * ((f8 w) * (f18 w)) + ((103 / 1000 : ℝ) * ((f8 w) * (f20 w)) + (21 / 100 : ℝ) * ((f8 w) * (cut0 w))))))) + (((((47 / 125 : ℝ) * ((f8 w) * (cut2 w)) + (107 / 500 : ℝ) * ((f9 w) * (f17 w))) + ((67 / 1000 : ℝ) * ((f9 w) * (cut0 w)) + ((417 / 1000 : ℝ) * ((f9 w) * (cut2 w)) + (57 / 1000 : ℝ) * ((f10 w) * (f10 w))))) + (((7 / 200 : ℝ) * ((f10 w) * (f14 w)) + ((33 / 250 : ℝ) * ((f10 w) * (f15 w)) + (22 / 125 : ℝ) * ((f12 w) * (f12 w)))) + ((87 / 250 : ℝ) * ((f12 w) * (f15 w)) + ((251 / 1000 : ℝ) * ((f13 w) * (f17 w)) + (19 / 100 : ℝ) * ((f13 w) * (cut2 w)))))) + ((((3 / 40 : ℝ) * ((f15 w) * (f15 w)) + (13 / 200 : ℝ) * ((f16 w) * (f16 w))) + ((47 / 500 : ℝ) * ((f16 w) * (f17 w)) + ((3 / 1000 : ℝ) * ((f17 w) * (cut1 w)) + (57 / 1000 : ℝ) * ((f18 w) * (cut2 w))))) + (((43 / 1000 : ℝ) * ((f19 w) * (cut2 w)) + ((27 / 8000 : ℝ) * (w 0 * w 0) + (9 / 1600 : ℝ) * (w 0 * w 1))) + ((27 / 4000 : ℝ) * (w 0 * w 2) + ((31 / 8000 : ℝ) * (w 0 * w 3) + (23 / 8000 : ℝ) * (w 0 * w 4)))))))) + (((((((3 / 1000 : ℝ) * (w 0 * w 5) + (3 / 1000 : ℝ) * (w 0 * w 6)) + ((29 / 8000 : ℝ) * (w 0 * w 7) + ((17 / 4000 : ℝ) * (w 0 * w 8) + (49 / 8000 : ℝ) * (w 0 * w 9)))) + (((3 / 1000 : ℝ) * (w 0 * w 10) + (7 / 2000 : ℝ) * (w 0 * w 11)) + ((9 / 2000 : ℝ) * (w 0 * w 12) + ((9 / 4000 : ℝ) * (w 1 * w 1) + (9 / 1600 : ℝ) * (w 1 * w 2))))) + ((((19 / 4000 : ℝ) * (w 1 * w 3) + (3 / 800 : ℝ) * (w 1 * w 4)) + ((31 / 8000 : ℝ) * (w 1 * w 5) + ((39 / 8000 : ℝ) * (w 1 * w 6) + (9 / 2000 : ℝ) * (w 1 * w 7)))) + (((41 / 8000 : ℝ) * (w 1 * w 8) + ((1 / 200 : ℝ) * (w 1 * w 9) + (31 / 8000 : ℝ) * (w 1 * w 10))) + ((7 / 1600 : ℝ) * (w 1 * w 11) + ((7 / 1600 : ℝ) * (w 1 * w 12) + (19 / 8000 : ℝ) * (w 2 * w 2)))))) + (((((39 / 8000 : ℝ) * (w 2 * w 3) + (31 / 8000 : ℝ) * (w 2 * w 4)) + ((1 / 250 : ℝ) * (w 2 * w 5) + ((1 / 200 : ℝ) * (w 2 * w 6) + (29 / 8000 : ℝ) * (w 2 * w 7)))) + (((21 / 4000 : ℝ) * (w 2 * w 8) + ((1 / 320 : ℝ) * (w 2 * w 9) + (1 / 250 : ℝ) * (w 2 * w 10))) + ((9 / 2000 : ℝ) * (w 2 * w 11) + ((11 / 2000 : ℝ) * (w 2 * w 12) + (1 / 400 : ℝ) * (w 3 * w 3))))) + ((((1 / 200 : ℝ) * (w 3 * w 4) + (33 / 8000 : ℝ) * (w 3 * w 5)) + ((41 / 8000 : ℝ) * (w 3 * w 6) + ((19 / 4000 : ℝ) * (w 3 * w 7) + (7 / 1600 : ℝ) * (w 3 * w 8)))) + (((17 / 4000 : ℝ) * (w 3 * w 9) + ((33 / 8000 : ℝ) * (w 3 * w 10) + (37 / 8000 : ℝ) * (w 3 * w 11))) + ((37 / 8000 : ℝ) * (w 3 * w 12) + ((531 / 2000 : ℝ) * (w 4 * w 4) + (41 / 8000 : ℝ) * (w 4 * w 5))))))) + ((((((41 / 8000 : ℝ) * (w 4 * w 6) + (19 / 4000 : ℝ) * (w 4 * w 7)) + ((7 / 1600 : ℝ) * (w 4 * w 8) + ((581 / 4000 : ℝ) * (w 4 * w 9) + (41 / 8000 : ℝ) * (w 4 * w 10)))) + (((37 / 8000 : ℝ) * (w 4 * w 11) + (641 / 1600 : ℝ) * (w 4 * w 12)) + ((21 / 8000 : ℝ) * (w 5 * w 5) + ((21 / 4000 : ℝ) * (w 5 * w 6) + (39 / 8000 : ℝ) * (w 5 * w 7))))) + ((((9 / 2000 : ℝ) * (w 5 * w 8) + (43 / 8000 : ℝ) * (w 5 * w 9)) + ((21 / 4000 : ℝ) * (w 5 * w 10) + ((19 / 4000 : ℝ) * (w 5 * w 11) + (19 / 4000 : ℝ) * (w 5 * w 12)))) + (((13 / 8000 : ℝ) * (w 6 * w 6) + ((39 / 8000 : ℝ) * (w 6 * w 7) + (7 / 2000 : ℝ) * (w 6 * w 8))) + ((43 / 8000 : ℝ) * (w 6 * w 9) + ((21 / 4000 : ℝ) * (w 6 * w 10) + (3 / 800 : ℝ) * (w 6 * w 11)))))) + (((((3 / 800 : ℝ) * (w 6 * w 12) + (9 / 4000 : ℝ) * (w 7 * w 7)) + ((33 / 8000 : ℝ) * (w 7 * w 8) + ((1 / 250 : ℝ) * (w 7 * w 9) + (39 / 8000 : ℝ) * (w 7 * w 10)))) + (((7 / 1600 : ℝ) * (w 7 * w 11) + ((43 / 8000 : ℝ) * (w 7 * w 12) + (3 / 1600 : ℝ) * (w 8 * w 8))) + ((9 / 1600 : ℝ) * (w 8 * w 9) + ((9 / 2000 : ℝ) * (w 8 * w 10) + (1 / 250 : ℝ) * (w 8 * w 11))))) + ((((1 / 250 : ℝ) * (w 8 * w 12) + (7 / 4000 : ℝ) * (w 9 * w 9)) + ((51 / 8000 : ℝ) * (w 9 * w 10) + ((39 / 8000 : ℝ) * (w 9 * w 11) + (31 / 8000 : ℝ) * (w 9 * w 12)))) + (((21 / 8000 : ℝ) * (w 10 * w 10) + ((19 / 4000 : ℝ) * (w 10 * w 11) + (19 / 4000 : ℝ) * (w 10 * w 12))) + ((17 / 8000 : ℝ) * (w 11 * w 11) + ((21 / 4000 : ℝ) * (w 11 * w 12) + (17 / 8000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h13)) (mul_nonneg (by norm_num) (mul_nonneg h1 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h36)) (mul_nonneg (by norm_num) (mul_nonneg h3 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h17)) (mul_nonneg (by norm_num) (mul_nonneg h4 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h22)) (mul_nonneg (by norm_num) (mul_nonneg h4 h28)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h29)) (mul_nonneg (by norm_num) (mul_nonneg h4 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h30)) (mul_nonneg (by norm_num) (mul_nonneg h7 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h25)) (mul_nonneg (by norm_num) (mul_nonneg h8 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h23)) (mul_nonneg (by norm_num) (mul_nonneg h11 h30))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h25)) (mul_nonneg (by norm_num) (mul_nonneg h13 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h20)) (mul_nonneg (by norm_num) (mul_nonneg h14 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h36)) (mul_nonneg (by norm_num) (mul_nonneg h17 h19)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h17 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (mul_nonneg (by norm_num) (mul_nonneg h17 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (mul_nonneg (by norm_num) (mul_nonneg h17 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h20)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (mul_nonneg (by norm_num) (mul_nonneg h21 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h34))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h36)) (mul_nonneg (by norm_num) (mul_nonneg h22 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h28)) (mul_nonneg (by norm_num) (mul_nonneg h25 h25)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h26 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h28)) (mul_nonneg (by norm_num) (mul_nonneg h29 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h35)) (mul_nonneg (by norm_num) (mul_nonneg h31 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, take000_0, take000_1, take000_2, take000_3, take000_4, take000_5, take000_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take000_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take000_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take000_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take000_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take000_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take000_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take000_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell000
end E128Session82f0.QFull
