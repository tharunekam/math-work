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

def take016_0 (w : W) : W := fun i => match i.val with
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
  | 11 => 0
  | _ => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))

def take016_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 7 + (w 8 + w 11)))
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take016_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take016_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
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
  | _ => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))

def take016_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take016_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take016_6 (w : W) : W := fun i => match i.val with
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

theorem cell016 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (h38 : 0 ≤ cut14 w)
    (h39 : 0 ≤ cut15 w)
    (h40 : 0 ≤ (-(cut16 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have cap0 : ∀ i, 0 ≤ take016_0 w i ∧ take016_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take016_0 w) = mass w / 2 := by
    norm_num [mass, take016_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((-(cut16 w)) + w 12) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have hi1 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f16 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have cap1 : ∀ i, 0 ≤ take016_1 w i ∧ take016_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take016_1 w) = mass w / 2 := by
    norm_num [mass, take016_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((2 * (f2 w) + f9 w) + (2 * (f10 w) + 3 * (f19 w))) + ((2 * ((-(cut1 w))) + cut13 w) + (cut15 w + (-(cut16 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have cap2 : ∀ i, 0 ≤ take016_2 w i ∧ take016_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
  have mass2 : mass (take016_2 w) = mass w / 2 := by
    norm_num [mass, take016_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have cap3 : ∀ i, 0 ≤ take016_3 w i ∧ take016_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take016_3 w) = mass w / 2 := by
    norm_num [mass, take016_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (((f0 w + 2 * (f2 w)) + (f9 w + f10 w)) + ((f17 w + 2 * (f19 w)) + ((-(cut1 w)) + (cut13 w + (-(cut16 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have cap4 : ∀ i, 0 ≤ take016_4 w i ∧ take016_4 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take016_4 w) = mass w / 2 := by
    norm_num [mass, take016_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f10 w + 2 * (f19 w))) + (((-(cut1 w)) + cut13 w) + (cut15 w + (-(cut16 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have hi5 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f0 w) + (1 / 2 : ℝ) * (f9 w)) + ((1 / 2 : ℝ) * (f10 w) + ((1 / 2 : ℝ) * (f16 w) + (1 / 2 : ℝ) * (cut14 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have cap5 : ∀ i, 0 ≤ take016_5 w i ∧ take016_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take016_5 w) = mass w / 2 := by
    norm_num [mass, take016_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((-(cut16 w)) + w 7) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have hi6 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16] ; ring
  have cap6 : ∀ i, 0 ≤ take016_6 w i ∧ take016_6 w i ≤ w i := by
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
  have mass6 : mass (take016_6 w) = mass w / 2 := by
    norm_num [mass, take016_6] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((1 / 100 : ℝ) * (energy (take016_0 w)) + ((73 / 1000 : ℝ) * (energy (take016_1 w)) + (63 / 500 : ℝ) * (energy (take016_2 w)))) + (((61 / 1000 : ℝ) * (energy (take016_3 w)) + (47 / 500 : ℝ) * (energy (take016_4 w))) + ((277 / 1000 : ℝ) * (energy (take016_5 w)) + (359 / 1000 : ℝ) * (energy (take016_6 w))))) := by
    calc
      0 ≤ ((((((((141 / 1000 : ℝ) * ((w 4) * (f4 w)) + (33 / 250 : ℝ) * ((w 4) * (cut13 w))) + ((3 / 4 : ℝ) * ((w 6) * (f1 w)) + ((1 / 50 : ℝ) * ((w 6) * (f4 w)) + (109 / 250 : ℝ) * ((w 8) * (f2 w))))) + (((213 / 1000 : ℝ) * ((w 10) * ((-(cut16 w)))) + (161 / 500 : ℝ) * ((w 12) * ((-(cut16 w))))) + ((27 / 250 : ℝ) * ((f0 w) * (f9 w)) + ((123 / 1000 : ℝ) * ((f0 w) * (f16 w)) + (429 / 1000 : ℝ) * ((f0 w) * (f17 w)))))) + ((((241 / 1000 : ℝ) * ((f0 w) * (f19 w)) + (71 / 500 : ℝ) * ((f0 w) * ((-(cut1 w))))) + ((93 / 1000 : ℝ) * ((f1 w) * (f2 w)) + ((93 / 1000 : ℝ) * ((f1 w) * (f7 w)) + (57 / 500 : ℝ) * ((f1 w) * (f17 w))))) + (((91 / 500 : ℝ) * ((f1 w) * (f19 w)) + (73 / 250 : ℝ) * ((f2 w) * (f2 w))) + ((179 / 500 : ℝ) * ((f2 w) * (f3 w)) + ((109 / 1000 : ℝ) * ((f2 w) * (f5 w)) + (39 / 250 : ℝ) * ((f2 w) * (f6 w))))))) + (((((81 / 500 : ℝ) * ((f2 w) * (f18 w)) + (857 / 1000 : ℝ) * ((f2 w) * (f19 w))) + ((241 / 1000 : ℝ) * ((f2 w) * ((-(cut12 w)))) + ((7 / 250 : ℝ) * ((f2 w) * (cut14 w)) + (9 / 250 : ℝ) * ((f2 w) * (cut15 w))))) + (((197 / 500 : ℝ) * ((f4 w) * (f9 w)) + (209 / 1000 : ℝ) * ((f4 w) * (f10 w))) + ((61 / 125 : ℝ) * ((f4 w) * (f16 w)) + ((19 / 50 : ℝ) * ((f4 w) * (f17 w)) + (7 / 250 : ℝ) * ((f4 w) * (f20 w)))))) + ((((119 / 500 : ℝ) * ((f4 w) * (cut13 w)) + (243 / 1000 : ℝ) * ((f4 w) * (cut14 w))) + ((223 / 1000 : ℝ) * ((f4 w) * ((-(cut16 w)))) + ((1 / 50 : ℝ) * ((f5 w) * (f17 w)) + (1 / 50 : ℝ) * ((f5 w) * (f19 w))))) + (((23 / 500 : ℝ) * ((f5 w) * ((-(cut16 w)))) + ((1 / 50 : ℝ) * ((f6 w) * (f10 w)) + (13 / 500 : ℝ) * ((f6 w) * (cut13 w)))) + ((1 / 200 : ℝ) * ((f7 w) * (cut13 w)) + ((23 / 500 : ℝ) * ((f7 w) * ((-(cut16 w)))) + (1 / 50 : ℝ) * ((f8 w) * (f18 w)))))))) + ((((((89 / 1000 : ℝ) * ((f8 w) * (f19 w)) + (79 / 500 : ℝ) * ((f8 w) * (cut14 w))) + ((29 / 1000 : ℝ) * ((f9 w) * (f10 w)) + ((149 / 1000 : ℝ) * ((f9 w) * (f19 w)) + (39 / 250 : ℝ) * ((f9 w) * ((-(cut1 w))))))) + (((57 / 500 : ℝ) * ((f9 w) * (cut14 w)) + (57 / 500 : ℝ) * ((f9 w) * (cut15 w))) + ((93 / 1000 : ℝ) * ((f10 w) * (f10 w)) + ((13 / 50 : ℝ) * ((f10 w) * ((-(cut1 w)))) + (137 / 1000 : ℝ) * ((f10 w) * (cut14 w)))))) + ((((201 / 1000 : ℝ) * ((f10 w) * (cut15 w)) + (209 / 500 : ℝ) * ((f10 w) * ((-(cut16 w))))) + ((31 / 250 : ℝ) * ((f12 w) * ((-(cut1 w)))) + ((13 / 500 : ℝ) * ((f12 w) * (cut13 w)) + (11 / 250 : ℝ) * ((f12 w) * (cut15 w))))) + (((17 / 500 : ℝ) * ((f17 w) * ((-(cut1 w)))) + (51 / 1000 : ℝ) * ((f17 w) * (cut13 w))) + ((1 / 50 : ℝ) * ((f18 w) * ((-(cut1 w)))) + ((1 / 50 : ℝ) * ((f18 w) * (cut15 w)) + (9 / 20 : ℝ) * ((f19 w) * (f19 w))))))) + (((((1 / 5 : ℝ) * ((f19 w) * ((-(cut1 w)))) + (3 / 25 : ℝ) * ((f19 w) * (cut13 w))) + ((547 / 1000 : ℝ) * ((f19 w) * ((-(cut16 w)))) + ((13 / 500 : ℝ) * ((f20 w) * (cut13 w)) + (21 / 500 : ℝ) * (((-(cut1 w))) * ((-(cut1 w))))))) + (((17 / 500 : ℝ) * (((-(cut1 w))) * (cut14 w)) + (109 / 200 : ℝ) * (((-(cut1 w))) * ((-(cut16 w))))) + ((169 / 1000 : ℝ) * (((-(cut12 w))) * (cut14 w)) + ((53 / 1000 : ℝ) * ((cut13 w) * (cut13 w)) + (199 / 1000 : ℝ) * ((cut13 w) * (cut14 w)))))) + ((((73 / 250 : ℝ) * ((cut14 w) * (cut14 w)) + (29 / 100 : ℝ) * ((cut15 w) * ((-(cut16 w))))) + ((14 / 125 : ℝ) * (((-(cut16 w))) * ((-(cut16 w)))) + ((1 / 256 : ℝ) * (w 0 * w 0) + (123 / 16000 : ℝ) * (w 0 * w 1)))) + (((103 / 16000 : ℝ) * (w 0 * w 2) + ((69 / 16000 : ℝ) * (w 0 * w 3) + (51 / 16000 : ℝ) * (w 0 * w 4))) + ((77 / 16000 : ℝ) * (w 0 * w 5) + ((97 / 16000 : ℝ) * (w 0 * w 6) + (81 / 16000 : ℝ) * (w 0 * w 7)))))))) + (((((((89 / 16000 : ℝ) * (w 0 * w 8) + (21 / 3200 : ℝ) * (w 0 * w 9)) + ((13 / 3200 : ℝ) * (w 0 * w 10) + ((133 / 16000 : ℝ) * (w 0 * w 11) + (97 / 16000 : ℝ) * (w 0 * w 12)))) + (((121 / 32000 : ℝ) * (w 1 * w 1) + (101 / 16000 : ℝ) * (w 1 * w 2)) + ((67 / 16000 : ℝ) * (w 1 * w 3) + ((49 / 16000 : ℝ) * (w 1 * w 4) + (3 / 640 : ℝ) * (w 1 * w 5))))) + ((((19 / 3200 : ℝ) * (w 1 * w 6) + (79 / 16000 : ℝ) * (w 1 * w 7)) + ((103 / 16000 : ℝ) * (w 1 * w 8) + ((103 / 16000 : ℝ) * (w 1 * w 9) + (63 / 16000 : ℝ) * (w 1 * w 10)))) + (((131 / 16000 : ℝ) * (w 1 * w 11) + (19 / 3200 : ℝ) * (w 1 * w 12)) + ((81 / 32000 : ℝ) * (w 2 * w 2) + ((79 / 16000 : ℝ) * (w 2 * w 3) + (77 / 16000 : ℝ) * (w 2 * w 4)))))) + (((((103 / 16000 : ℝ) * (w 2 * w 5) + (107 / 16000 : ℝ) * (w 2 * w 6)) + ((107 / 16000 : ℝ) * (w 2 * w 7) + ((99 / 16000 : ℝ) * (w 2 * w 8) + (83 / 16000 : ℝ) * (w 2 * w 9)))) + (((91 / 16000 : ℝ) * (w 2 * w 10) + (19 / 3200 : ℝ) * (w 2 * w 11)) + ((107 / 16000 : ℝ) * (w 2 * w 12) + ((77 / 32000 : ℝ) * (w 3 * w 3) + (107 / 16000 : ℝ) * (w 3 * w 4))))) + ((((117 / 16000 : ℝ) * (w 3 * w 5) + (21 / 3200 : ℝ) * (w 3 * w 6)) + ((121 / 16000 : ℝ) * (w 3 * w 7) + ((97 / 16000 : ℝ) * (w 3 * w 8) + (13 / 3200 : ℝ) * (w 3 * w 9)))) + (((121 / 16000 : ℝ) * (w 3 * w 10) + ((93 / 16000 : ℝ) * (w 3 * w 11) + (21 / 3200 : ℝ) * (w 3 * w 12))) + ((533 / 6400 : ℝ) * (w 4 * w 4) + ((131 / 16000 : ℝ) * (w 4 * w 5) + (119 / 16000 : ℝ) * (w 4 * w 6))))))) + ((((((103 / 16000 : ℝ) * (w 4 * w 7) + (111 / 16000 : ℝ) * (w 4 * w 8)) + ((63 / 16000 : ℝ) * (w 4 * w 9) + ((27 / 3200 : ℝ) * (w 4 * w 10) + (3 / 640 : ℝ) * (w 4 * w 11)))) + (((103 / 16000 : ℝ) * (w 4 * w 12) + (93 / 32000 : ℝ) * (w 5 * w 5)) + ((81 / 16000 : ℝ) * (w 5 * w 6) + ((97 / 16000 : ℝ) * (w 5 * w 7) + (89 / 16000 : ℝ) * (w 5 * w 8))))) + ((((21 / 3200 : ℝ) * (w 5 * w 9) + (113 / 16000 : ℝ) * (w 5 * w 10)) + ((69 / 16000 : ℝ) * (w 5 * w 11) + ((81 / 16000 : ℝ) * (w 5 * w 12) + (101 / 32000 : ℝ) * (w 6 * w 6)))) + (((53 / 16000 : ℝ) * (w 6 * w 7) + ((109 / 16000 : ℝ) * (w 6 * w 8) + (93 / 16000 : ℝ) * (w 6 * w 9))) + ((101 / 16000 : ℝ) * (w 6 * w 10) + ((73 / 16000 : ℝ) * (w 6 * w 11) + (101 / 16000 : ℝ) * (w 6 * w 12)))))) + (((((69 / 32000 : ℝ) * (w 7 * w 7) + (77 / 16000 : ℝ) * (w 7 * w 8)) + ((1 / 128 : ℝ) * (w 7 * w 9) + ((101 / 16000 : ℝ) * (w 7 * w 10) + (73 / 16000 : ℝ) * (w 7 * w 11)))) + (((117 / 16000 : ℝ) * (w 7 * w 12) + (117 / 32000 : ℝ) * (w 8 * w 8)) + ((17 / 3200 : ℝ) * (w 8 * w 9) + ((109 / 16000 : ℝ) * (w 8 * w 10) + (81 / 16000 : ℝ) * (w 8 * w 11))))) + ((((93 / 16000 : ℝ) * (w 8 * w 12) + (117 / 32000 : ℝ) * (w 9 * w 9)) + ((61 / 16000 : ℝ) * (w 9 * w 10) + ((129 / 16000 : ℝ) * (w 9 * w 11) + (77 / 16000 : ℝ) * (w 9 * w 12)))) + (((133 / 32000 : ℝ) * (w 10 * w 10) + ((73 / 16000 : ℝ) * (w 10 * w 11) + (101 / 16000 : ℝ) * (w 10 * w 12))) + ((109 / 32000 : ℝ) * (w 11 * w 11) + ((89 / 16000 : ℝ) * (w 11 * w 12) + (101 / 32000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h17)) (mul_nonneg (by norm_num) (mul_nonneg h4 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h17)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h40)) (mul_nonneg (by norm_num) (mul_nonneg h12 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h29)) (mul_nonneg (by norm_num) (mul_nonneg h13 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (mul_nonneg (by norm_num) (mul_nonneg h13 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h20)) (mul_nonneg (by norm_num) (mul_nonneg h14 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (mul_nonneg (by norm_num) (mul_nonneg h17 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h37)) (mul_nonneg (by norm_num) (mul_nonneg h17 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h30)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h40)) (mul_nonneg (by norm_num) (mul_nonneg h21 h31)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h32)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h38)) (mul_nonneg (by norm_num) (mul_nonneg h22 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h37)) (mul_nonneg (by norm_num) (mul_nonneg h25 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h35)) (mul_nonneg (by norm_num) (mul_nonneg h30 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h39)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (mul_nonneg (by norm_num) (mul_nonneg h35 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h38)) (mul_nonneg (by norm_num) (mul_nonneg h35 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h38)) (mul_nonneg (by norm_num) (mul_nonneg h39 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, take016_0, take016_1, take016_2, take016_3, take016_4, take016_5, take016_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take016_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take016_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take016_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take016_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take016_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take016_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take016_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell016
end E128Session82f0.QFull
