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

def take045_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 9) + (w 10 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take045_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - (((w 4 + w 5) + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => w 9
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take045_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + w 12))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take045_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take045_4 (w : W) : W := fun i => match i.val with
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

def take045_5 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))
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
  | _ => w 12

def take045_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell045 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (_h36 : 0 ≤ cut46 w)
    (h37 : 0 ≤ cut47 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 9) + (w 10 + w 11))) := by
    calc
      0 ≤ (cut47 w + w 8) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have hi0 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 9) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f8 w + (f12 w + f13 w)) + (f14 w + ((-(cut0 w)) + cut47 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have cap0 : ∀ i, 0 ≤ take045_0 w i ∧ take045_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take045_0 w) = mass w / 2 := by
    norm_num [mass, take045_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - (((w 4 + w 5) + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11))) := by
    calc
      0 ≤ cut47 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - (((w 4 + w 5) + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11)))) := by
    calc
      0 ≤ (f12 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have cap1 : ∀ i, 0 ≤ take045_1 w i ∧ take045_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take045_1 w) = mass w / 2 := by
    norm_num [mass, take045_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + w 12)) := by
    calc
      0 ≤ (f12 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + w 12))) := by
    calc
      0 ≤ cut47 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have cap2 : ∀ i, 0 ≤ take045_2 w i ∧ take045_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take045_2 w) = mass w / 2 := by
    norm_num [mass, take045_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f4 w + (f12 w + f13 w)) + (f15 w + (cut45 w + cut47 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have hi3 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have cap3 : ∀ i, 0 ≤ take045_3 w i ∧ take045_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take045_3 w) = mass w / 2 := by
    norm_num [mass, take045_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f10 w + (f12 w + f13 w)) + (f15 w + ((-(cut0 w)) + cut47 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ (cut47 w + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have cap4 : ∀ i, 0 ≤ take045_4 w i ∧ take045_4 w i ≤ w i := by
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
  have mass4 : mass (take045_4 w) = mass w / 2 := by
    norm_num [mass, take045_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f10 w + 2 * (f13 w)) + (f15 w + ((-(cut0 w)) + cut47 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (cut47 w + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have cap5 : ∀ i, 0 ≤ take045_5 w i ∧ take045_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take045_5 w) = mass w / 2 := by
    norm_num [mass, take045_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f8 w + (f12 w + f13 w)) + (f17 w + ((-(cut0 w)) + cut47 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47] ; ring
  have cap6 : ∀ i, 0 ≤ take045_6 w i ∧ take045_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take045_6 w) = mass w / 2 := by
    norm_num [mass, take045_6] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((3 / 500 : ℝ) * (energy (take045_0 w)) + ((57 / 500 : ℝ) * (energy (take045_1 w)) + (61 / 1000 : ℝ) * (energy (take045_2 w)))) + (((139 / 500 : ℝ) * (energy (take045_3 w)) + (207 / 1000 : ℝ) * (energy (take045_4 w))) + ((1 / 250 : ℝ) * (energy (take045_5 w)) + (33 / 100 : ℝ) * (energy (take045_6 w))))) := by
    calc
      0 ≤ ((((((((31 / 100 : ℝ) * ((w 1) * (f13 w)) + (41 / 250 : ℝ) * ((w 1) * (f15 w))) + ((9 / 1000 : ℝ) * ((w 1) * (cut45 w)) + ((33 / 100 : ℝ) * ((w 2) * (f17 w)) + (41 / 1000 : ℝ) * ((w 4) * (f3 w))))) + (((431 / 1000 : ℝ) * ((w 4) * (f4 w)) + (13 / 1000 : ℝ) * ((w 4) * (f6 w))) + ((13 / 1000 : ℝ) * ((w 4) * (f7 w)) + ((1 / 5 : ℝ) * ((w 4) * (f8 w)) + (19 / 1000 : ℝ) * ((w 4) * (f13 w)))))) + ((((891 / 1000 : ℝ) * ((w 4) * (cut45 w)) + (7 / 200 : ℝ) * ((w 4) * (cut47 w))) + ((77 / 1000 : ℝ) * ((w 5) * (f8 w)) + ((297 / 1000 : ℝ) * ((w 5) * (cut47 w)) + (1 / 500 : ℝ) * ((w 6) * (f6 w))))) + (((87 / 500 : ℝ) * ((w 6) * (f13 w)) + ((9 / 1000 : ℝ) * ((w 8) * (f2 w)) + (227 / 1000 : ℝ) * ((w 8) * (f8 w)))) + ((2 / 25 : ℝ) * ((w 9) * (cut47 w)) + ((231 / 1000 : ℝ) * ((w 10) * (f4 w)) + (47 / 1000 : ℝ) * ((w 10) * (f6 w))))))) + (((((109 / 500 : ℝ) * ((w 10) * (f10 w)) + (157 / 1000 : ℝ) * ((w 10) * (f13 w))) + ((39 / 500 : ℝ) * ((w 10) * (cut45 w)) + ((33 / 100 : ℝ) * ((w 12) * (cut47 w)) + (127 / 500 : ℝ) * ((f0 w) * (f10 w))))) + (((23 / 250 : ℝ) * ((f1 w) * (f2 w)) + (19 / 250 : ℝ) * ((f1 w) * (f20 w))) + ((41 / 1000 : ℝ) * ((f2 w) * (f3 w)) + ((41 / 200 : ℝ) * ((f2 w) * (f5 w)) + (1 / 25 : ℝ) * ((f2 w) * (f6 w)))))) + ((((33 / 100 : ℝ) * ((f2 w) * (f8 w)) + (237 / 1000 : ℝ) * ((f2 w) * ((-(cut0 w))))) + ((509 / 1000 : ℝ) * ((f2 w) * (cut45 w)) + ((69 / 500 : ℝ) * ((f3 w) * (f12 w)) + (13 / 1000 : ℝ) * ((f3 w) * (f16 w))))) + (((9 / 100 : ℝ) * ((f4 w) * (f7 w)) + ((269 / 1000 : ℝ) * ((f4 w) * (f10 w)) + (89 / 200 : ℝ) * ((f4 w) * (f12 w)))) + ((23 / 200 : ℝ) * ((f4 w) * (f17 w)) + ((189 / 1000 : ℝ) * ((f4 w) * ((-(cut0 w)))) + (3 / 200 : ℝ) * ((f6 w) * (f6 w)))))))) + ((((((13 / 500 : ℝ) * ((f6 w) * (f8 w)) + (13 / 1000 : ℝ) * ((f6 w) * (f12 w))) + ((22 / 125 : ℝ) * ((f6 w) * (f13 w)) + ((77 / 1000 : ℝ) * ((f6 w) * (f15 w)) + (103 / 1000 : ℝ) * ((f6 w) * (f17 w))))) + (((3 / 40 : ℝ) * ((f6 w) * (f20 w)) + (71 / 200 : ℝ) * ((f6 w) * (cut47 w))) + ((229 / 1000 : ℝ) * ((f7 w) * (f13 w)) + ((151 / 500 : ℝ) * ((f7 w) * (cut45 w)) + (33 / 250 : ℝ) * ((f7 w) * (cut47 w)))))) + ((((149 / 500 : ℝ) * ((f8 w) * (f10 w)) + (21 / 200 : ℝ) * ((f8 w) * (f15 w))) + ((1 / 2 : ℝ) * ((f8 w) * (cut47 w)) + ((31 / 250 : ℝ) * ((f9 w) * (f15 w)) + (677 / 1000 : ℝ) * ((f10 w) * (f12 w))))) + (((19 / 250 : ℝ) * ((f10 w) * ((-(cut0 w)))) + ((169 / 1000 : ℝ) * ((f10 w) * (cut47 w)) + (179 / 1000 : ℝ) * ((f12 w) * (f13 w)))) + ((813 / 1000 : ℝ) * ((f12 w) * (f15 w)) + ((19 / 250 : ℝ) * ((f12 w) * (f20 w)) + (187 / 1000 : ℝ) * ((f13 w) * (f16 w))))))) + (((((3 / 40 : ℝ) * ((f13 w) * (f17 w)) + (1 / 40 : ℝ) * ((f13 w) * (f20 w))) + ((117 / 500 : ℝ) * ((f14 w) * (cut47 w)) + ((41 / 1000 : ℝ) * ((f15 w) * (f15 w)) + (13 / 125 : ℝ) * ((f15 w) * (f16 w))))) + (((41 / 250 : ℝ) * ((f15 w) * (f17 w)) + (103 / 1000 : ℝ) * ((f15 w) * ((-(cut0 w))))) + ((17 / 500 : ℝ) * ((f15 w) * (cut45 w)) + ((293 / 1000 : ℝ) * ((f17 w) * (cut45 w)) + (159 / 500 : ℝ) * ((f17 w) * (cut47 w)))))) + ((((3 / 125 : ℝ) * ((f18 w) * (cut47 w)) + (41 / 1000 : ℝ) * ((f19 w) * (f20 w))) + ((53 / 250 : ℝ) * ((f20 w) * ((-(cut0 w)))) + ((173 / 1000 : ℝ) * ((cut45 w) * (cut47 w)) + (137 / 32000 : ℝ) * (w 0 * w 0)))) + (((137 / 16000 : ℝ) * (w 0 * w 1) + ((117 / 16000 : ℝ) * (w 0 * w 2) + (119 / 16000 : ℝ) * (w 0 * w 3))) + ((99 / 16000 : ℝ) * (w 0 * w 4) + ((21 / 3200 : ℝ) * (w 0 * w 5) + (101 / 16000 : ℝ) * (w 0 * w 6)))))))) + (((((((87 / 16000 : ℝ) * (w 0 * w 7) + (99 / 16000 : ℝ) * (w 0 * w 8)) + ((101 / 16000 : ℝ) * (w 0 * w 9) + ((113 / 16000 : ℝ) * (w 0 * w 10) + (117 / 16000 : ℝ) * (w 0 * w 11)))) + (((121 / 16000 : ℝ) * (w 0 * w 12) + (137 / 32000 : ℝ) * (w 1 * w 1)) + ((117 / 16000 : ℝ) * (w 1 * w 2) + ((103 / 16000 : ℝ) * (w 1 * w 3) + (99 / 16000 : ℝ) * (w 1 * w 4))))) + ((((21 / 3200 : ℝ) * (w 1 * w 5) + (133 / 16000 : ℝ) * (w 1 * w 6)) + ((103 / 16000 : ℝ) * (w 1 * w 7) + ((23 / 3200 : ℝ) * (w 1 * w 8) + (117 / 16000 : ℝ) * (w 1 * w 9)))) + (((97 / 16000 : ℝ) * (w 1 * w 10) + ((133 / 16000 : ℝ) * (w 1 * w 11) + (89 / 16000 : ℝ) * (w 1 * w 12))) + ((129 / 32000 : ℝ) * (w 2 * w 2) + ((23 / 3200 : ℝ) * (w 2 * w 3) + (111 / 16000 : ℝ) * (w 2 * w 4)))))) + (((((101 / 16000 : ℝ) * (w 2 * w 5) + (113 / 16000 : ℝ) * (w 2 * w 6)) + ((131 / 16000 : ℝ) * (w 2 * w 7) + ((19 / 3200 : ℝ) * (w 2 * w 8) + (129 / 16000 : ℝ) * (w 2 * w 9)))) + (((2093 / 16000 : ℝ) * (w 2 * w 10) + (113 / 16000 : ℝ) * (w 2 * w 11)) + ((101 / 16000 : ℝ) * (w 2 * w 12) + ((101 / 32000 : ℝ) * (w 3 * w 3) + (113 / 16000 : ℝ) * (w 3 * w 4))))) + ((((119 / 16000 : ℝ) * (w 3 * w 5) + (131 / 16000 : ℝ) * (w 3 * w 6)) + ((133 / 16000 : ℝ) * (w 3 * w 7) + ((113 / 16000 : ℝ) * (w 3 * w 8) + (23 / 3200 : ℝ) * (w 3 * w 9)))) + (((111 / 16000 : ℝ) * (w 3 * w 10) + ((23 / 3200 : ℝ) * (w 3 * w 11) + (103 / 16000 : ℝ) * (w 3 * w 12))) + ((1 / 256 : ℝ) * (w 4 * w 4) + ((131 / 16000 : ℝ) * (w 4 * w 5) + (127 / 16000 : ℝ) * (w 4 * w 6))))))) + ((((((129 / 16000 : ℝ) * (w 4 * w 7) + (109 / 16000 : ℝ) * (w 4 * w 8)) + ((5151 / 16000 : ℝ) * (w 4 * w 9) + ((779 / 16000 : ℝ) * (w 4 * w 10) + (111 / 16000 : ℝ) * (w 4 * w 11)))) + (((131 / 16000 : ℝ) * (w 4 * w 12) + (21 / 6400 : ℝ) * (w 5 * w 5)) + ((117 / 16000 : ℝ) * (w 5 * w 6) + ((119 / 16000 : ℝ) * (w 5 * w 7) + (131 / 16000 : ℝ) * (w 5 * w 8))))) + ((((117 / 16000 : ℝ) * (w 5 * w 9) + (113 / 16000 : ℝ) * (w 5 * w 10)) + ((117 / 16000 : ℝ) * (w 5 * w 11) + ((137 / 16000 : ℝ) * (w 5 * w 12) + (97 / 32000 : ℝ) * (w 6 * w 6)))) + (((23 / 3200 : ℝ) * (w 6 * w 7) + ((127 / 16000 : ℝ) * (w 6 * w 8) + (113 / 16000 : ℝ) * (w 6 * w 9))) + ((1 / 128 : ℝ) * (w 6 * w 10) + ((113 / 16000 : ℝ) * (w 6 * w 11) + (117 / 16000 : ℝ) * (w 6 * w 12)))))) + (((((133 / 32000 : ℝ) * (w 7 * w 7) + (97 / 16000 : ℝ) * (w 7 * w 8)) + ((23 / 3200 : ℝ) * (w 7 * w 9) + ((111 / 16000 : ℝ) * (w 7 * w 10) + (99 / 16000 : ℝ) * (w 7 * w 11)))) + (((119 / 16000 : ℝ) * (w 7 * w 12) + (1 / 256 : ℝ) * (w 8 * w 8)) + ((19 / 3200 : ℝ) * (w 8 * w 9) + ((139 / 16000 : ℝ) * (w 8 * w 10) + (143 / 16000 : ℝ) * (w 8 * w 11))))) + ((((23 / 3200 : ℝ) * (w 8 * w 12) + (97 / 32000 : ℝ) * (w 9 * w 9)) + ((109 / 16000 : ℝ) * (w 9 * w 10) + ((113 / 16000 : ℝ) * (w 9 * w 11) + (133 / 16000 : ℝ) * (w 9 * w 12)))) + (((121 / 32000 : ℝ) * (w 10 * w 10) + ((109 / 16000 : ℝ) * (w 10 * w 11) + (29 / 3200 : ℝ) * (w 10 * w 12))) + ((129 / 32000 : ℝ) * (w 11 * w 11) + ((117 / 16000 : ℝ) * (w 11 * w 12) + (21 / 6400 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h26)) (mul_nonneg (by norm_num) (mul_nonneg h1 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h30)) (mul_nonneg (by norm_num) (mul_nonneg h4 h16))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h17)) (mul_nonneg (by norm_num) (mul_nonneg h4 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h21)) (mul_nonneg (by norm_num) (mul_nonneg h4 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h35)) (mul_nonneg (by norm_num) (mul_nonneg h4 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h37)) (mul_nonneg (by norm_num) (mul_nonneg h6 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h15)) (mul_nonneg (by norm_num) (mul_nonneg h8 h21)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h17)) (mul_nonneg (by norm_num) (mul_nonneg h10 h19))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h23)) (mul_nonneg (by norm_num) (mul_nonneg h10 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h37)) (mul_nonneg (by norm_num) (mul_nonneg h13 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h25)) (mul_nonneg (by norm_num) (mul_nonneg h16 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h17 h25)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h28)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h20 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h23)) (mul_nonneg (by norm_num) (mul_nonneg h21 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h28)) (mul_nonneg (by norm_num) (mul_nonneg h23 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (mul_nonneg (by norm_num) (mul_nonneg h25 h26)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h33)) (mul_nonneg (by norm_num) (mul_nonneg h26 h29))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h26 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h28)) (mul_nonneg (by norm_num) (mul_nonneg h28 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h30)) (mul_nonneg (by norm_num) (mul_nonneg h28 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h35)) (mul_nonneg (by norm_num) (mul_nonneg h30 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, take045_0, take045_1, take045_2, take045_3, take045_4, take045_5, take045_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take045_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take045_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take045_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take045_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take045_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take045_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take045_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell045
end E128Session82f0.QFull
