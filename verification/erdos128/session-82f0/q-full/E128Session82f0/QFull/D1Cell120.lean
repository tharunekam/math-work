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

def take120_0 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))

def take120_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 11)))

def take120_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take120_3 (w : W) : W := fun i => match i.val with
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

def take120_4 (w : W) : W := fun i => match i.val with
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

def take120_5 (w : W) : W := fun i => match i.val with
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

def take120_6 (w : W) : W := fun i => match i.val with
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

theorem cell120 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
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
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ (-(cut84 w)))
    (h38 : 0 ≤ (-(cut119 w)))
    (h39 : 0 ≤ cut120 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f5 w + (f8 w + f10 w)) + (f19 w + ((-(cut76 w)) + cut120 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have cap0 : ∀ i, 0 ≤ take120_0 w i ∧ take120_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take120_0 w) = mass w / 2 := by
    norm_num [mass, take120_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ cut120 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f0 w + f4 w) + (f8 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have cap1 : ∀ i, 0 ≤ take120_1 w i ∧ take120_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take120_1 w) = mass w / 2 := by
    norm_num [mass, take120_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f0 w + (f10 w + f15 w)) + (f19 w + ((-(cut45 w)) + cut120 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have cap2 : ∀ i, 0 ≤ take120_2 w i ∧ take120_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take120_2 w) = mass w / 2 := by
    norm_num [mass, take120_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f0 w + (f10 w + f15 w)) + (f19 w + ((-(cut45 w)) + cut120 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have cap3 : ∀ i, 0 ≤ take120_3 w i ∧ take120_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take120_3 w) = mass w / 2 := by
    norm_num [mass, take120_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f10 w + (f13 w + f15 w)) + (f19 w + ((-(cut0 w)) + cut120 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have cap4 : ∀ i, 0 ≤ take120_4 w i ∧ take120_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
  have mass4 : mass (take120_4 w) = mass w / 2 := by
    norm_num [mass, take120_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f7 w + (f10 w + f15 w)) + (f19 w + ((-(cut0 w)) + cut120 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have cap5 : ∀ i, 0 ≤ take120_5 w i ∧ take120_5 w i ≤ w i := by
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
  have mass5 : mass (take120_5 w) = mass w / 2 := by
    norm_num [mass, take120_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f8 w + (f10 w + f15 w)) + (f19 w + ((-(cut45 w)) + cut120 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have hi6 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120] ; ring
  have cap6 : ∀ i, 0 ≤ take120_6 w i ∧ take120_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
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
  have mass6 : mass (take120_6 w) = mass w / 2 := by
    norm_num [mass, take120_6] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((11 / 125 : ℝ) * (energy (take120_0 w)) + ((47 / 1000 : ℝ) * (energy (take120_1 w)) + (47 / 1000 : ℝ) * (energy (take120_2 w)))) + (((59 / 500 : ℝ) * (energy (take120_3 w)) + (7 / 200 : ℝ) * (energy (take120_4 w))) + ((153 / 1000 : ℝ) * (energy (take120_5 w)) + (64 / 125 : ℝ) * (energy (take120_6 w))))) := by
    calc
      0 ≤ ((((((((129 / 1000 : ℝ) * ((w 0) * (f19 w)) + (147 / 500 : ℝ) * ((w 1) * (f5 w))) + ((3 / 125 : ℝ) * ((w 4) * (f6 w)) + ((259 / 1000 : ℝ) * ((w 4) * (f8 w)) + (3 / 125 : ℝ) * ((w 4) * (f12 w))))) + (((41 / 500 : ℝ) * ((w 4) * ((-(cut0 w)))) + (47 / 1000 : ℝ) * ((w 4) * ((-(cut84 w))))) + ((141 / 1000 : ℝ) * ((w 4) * (cut120 w)) + ((53 / 500 : ℝ) * ((w 5) * (cut120 w)) + (47 / 500 : ℝ) * ((w 6) * (f5 w)))))) + ((((247 / 500 : ℝ) * ((w 8) * (f8 w)) + (47 / 500 : ℝ) * ((w 8) * (f15 w))) + ((459 / 1000 : ℝ) * ((w 8) * (f19 w)) + ((47 / 200 : ℝ) * ((w 8) * ((-(cut45 w)))) + (553 / 1000 : ℝ) * ((w 8) * (cut120 w))))) + (((141 / 1000 : ℝ) * ((w 10) * (f4 w)) + (7 / 200 : ℝ) * ((w 10) * (f19 w))) + ((347 / 500 : ℝ) * ((w 12) * (f19 w)) + ((71 / 1000 : ℝ) * ((f0 w) * (f20 w)) + (429 / 1000 : ℝ) * ((f0 w) * (cut120 w))))))) + (((((53 / 250 : ℝ) * ((f1 w) * (f8 w)) + (1129 / 1000 : ℝ) * ((f1 w) * (f10 w))) + ((847 / 1000 : ℝ) * ((f1 w) * (f15 w)) + ((353 / 500 : ℝ) * ((f1 w) * (f19 w)) + (3 / 125 : ℝ) * ((f1 w) * (f20 w))))) + (((541 / 500 : ℝ) * ((f1 w) * ((-(cut45 w)))) + (947 / 1000 : ℝ) * ((f1 w) * (cut120 w))) + ((3 / 125 : ℝ) * ((f2 w) * (f8 w)) + ((22 / 125 : ℝ) * ((f2 w) * (cut120 w)) + (71 / 1000 : ℝ) * ((f4 w) * (f6 w)))))) + ((((47 / 1000 : ℝ) * ((f4 w) * (f10 w)) + (541 / 1000 : ℝ) * ((f4 w) * (f19 w))) + ((53 / 500 : ℝ) * ((f4 w) * ((-(cut0 w)))) + ((141 / 1000 : ℝ) * ((f4 w) * ((-(cut45 w)))) + (47 / 500 : ℝ) * ((f4 w) * ((-(cut76 w))))))) + (((147 / 200 : ℝ) * ((f4 w) * (cut120 w)) + ((1 / 5 : ℝ) * ((f5 w) * (f8 w)) + (929 / 1000 : ℝ) * ((f5 w) * (f10 w)))) + ((53 / 500 : ℝ) * ((f5 w) * (f15 w)) + ((153 / 200 : ℝ) * ((f5 w) * ((-(cut45 w)))) + (3 / 125 : ℝ) * ((f5 w) * ((-(cut84 w)))))))))) + ((((((47 / 1000 : ℝ) * ((f5 w) * (cut120 w)) + (141 / 500 : ℝ) * ((f6 w) * (f10 w))) + ((53 / 250 : ℝ) * ((f6 w) * (f15 w)) + ((3 / 125 : ℝ) * ((f6 w) * (f17 w)) + (3 / 125 : ℝ) * ((f6 w) * (f19 w))))) + (((329 / 1000 : ℝ) * ((f7 w) * (f10 w)) + (153 / 500 : ℝ) * ((f8 w) * (f8 w))) + ((3 / 250 : ℝ) * ((f8 w) * ((-(cut0 w)))) + ((203 / 500 : ℝ) * ((f8 w) * (cut120 w)) + (153 / 1000 : ℝ) * ((f9 w) * (f19 w)))))) + ((((341 / 1000 : ℝ) * ((f9 w) * (cut120 w)) + (53 / 250 : ℝ) * ((f10 w) * (f10 w))) + ((47 / 1000 : ℝ) * ((f10 w) * (f12 w)) + ((71 / 1000 : ℝ) * ((f10 w) * (f14 w)) + (153 / 500 : ℝ) * ((f10 w) * (f17 w))))) + (((341 / 500 : ℝ) * ((f10 w) * ((-(cut0 w)))) + (153 / 500 : ℝ) * ((f10 w) * ((-(cut76 w))))) + ((141 / 1000 : ℝ) * ((f10 w) * ((-(cut119 w)))) + ((3 / 125 : ℝ) * ((f10 w) * (cut120 w)) + (47 / 1000 : ℝ) * ((f13 w) * (f19 w))))))) + (((((53 / 250 : ℝ) * ((f15 w) * (f15 w)) + (2 / 5 : ℝ) * ((f15 w) * (f18 w))) + ((3 / 125 : ℝ) * ((f16 w) * ((-(cut45 w)))) + ((59 / 1000 : ℝ) * ((f17 w) * ((-(cut0 w)))) + (3 / 125 : ℝ) * ((f18 w) * ((-(cut45 w))))))) + (((247 / 1000 : ℝ) * ((f19 w) * ((-(cut84 w)))) + (47 / 500 : ℝ) * ((f19 w) * ((-(cut119 w))))) + ((53 / 250 : ℝ) * (((-(cut0 w))) * ((-(cut0 w)))) + ((153 / 500 : ℝ) * (((-(cut0 w))) * ((-(cut76 w)))) + (329 / 1000 : ℝ) * (((-(cut45 w))) * ((-(cut76 w)))))))) + ((((47 / 500 : ℝ) * (((-(cut76 w))) * ((-(cut76 w)))) + (559 / 1000 : ℝ) * (((-(cut84 w))) * (cut120 w))) + ((71 / 1000 : ℝ) * (((-(cut119 w))) * (cut120 w)) + ((51 / 12800 : ℝ) * (w 0 * w 0) + (223 / 32000 : ℝ) * (w 0 * w 1)))) + (((247 / 32000 : ℝ) * (w 0 * w 2) + ((239 / 32000 : ℝ) * (w 0 * w 3) + (279 / 32000 : ℝ) * (w 0 * w 4))) + ((299 / 32000 : ℝ) * (w 0 * w 5) + ((291 / 32000 : ℝ) * (w 0 * w 6) + (259 / 32000 : ℝ) * (w 0 * w 7)))))))) + (((((((231 / 32000 : ℝ) * (w 0 * w 8) + (211 / 32000 : ℝ) * (w 0 * w 9)) + ((59 / 6400 : ℝ) * (w 0 * w 10) + ((223 / 32000 : ℝ) * (w 0 * w 11) + (267 / 32000 : ℝ) * (w 0 * w 12)))) + (((191 / 64000 : ℝ) * (w 1 * w 1) + (279 / 32000 : ℝ) * (w 1 * w 2)) + ((271 / 32000 : ℝ) * (w 1 * w 3) + ((311 / 32000 : ℝ) * (w 1 * w 4) + (331 / 32000 : ℝ) * (w 1 * w 5))))) + ((((291 / 32000 : ℝ) * (w 1 * w 6) + (291 / 32000 : ℝ) * (w 1 * w 7)) + ((231 / 32000 : ℝ) * (w 1 * w 8) + ((211 / 32000 : ℝ) * (w 1 * w 9) + (59 / 6400 : ℝ) * (w 1 * w 10)))) + (((191 / 32000 : ℝ) * (w 1 * w 11) + (47 / 6400 : ℝ) * (w 1 * w 12)) + ((303 / 64000 : ℝ) * (w 2 * w 2) + ((59 / 6400 : ℝ) * (w 2 * w 3) + (271 / 32000 : ℝ) * (w 2 * w 4)))))) + (((((259 / 32000 : ℝ) * (w 2 * w 5) + (219 / 32000 : ℝ) * (w 2 * w 6)) + ((283 / 32000 : ℝ) * (w 2 * w 7) + ((223 / 32000 : ℝ) * (w 2 * w 8) + (267 / 32000 : ℝ) * (w 2 * w 9)))) + (((223 / 32000 : ℝ) * (w 2 * w 10) + (247 / 32000 : ℝ) * (w 2 * w 11)) + ((227 / 32000 : ℝ) * (w 2 * w 12) + ((287 / 64000 : ℝ) * (w 3 * w 3) + (263 / 32000 : ℝ) * (w 3 * w 4))))) + ((((251 / 32000 : ℝ) * (w 3 * w 5) + (211 / 32000 : ℝ) * (w 3 * w 6)) + ((11 / 1280 : ℝ) * (w 3 * w 7) + ((247 / 32000 : ℝ) * (w 3 * w 8) + (259 / 32000 : ℝ) * (w 3 * w 9)))) + (((247 / 32000 : ℝ) * (w 3 * w 10) + ((239 / 32000 : ℝ) * (w 3 * w 11) + (251 / 32000 : ℝ) * (w 3 * w 12))) + ((7 / 2560 : ℝ) * (w 4 * w 4) + ((39 / 6400 : ℝ) * (w 4 * w 5) + (219 / 32000 : ℝ) * (w 4 * w 6))))))) + ((((((219 / 32000 : ℝ) * (w 4 * w 7) + (51 / 6400 : ℝ) * (w 4 * w 8)) + ((299 / 32000 : ℝ) * (w 4 * w 9) + ((191 / 32000 : ℝ) * (w 4 * w 10) + (279 / 32000 : ℝ) * (w 4 * w 11)))) + (((259 / 32000 : ℝ) * (w 4 * w 12) + (151 / 64000 : ℝ) * (w 5 * w 5)) + ((207 / 32000 : ℝ) * (w 5 * w 6) + ((207 / 32000 : ℝ) * (w 5 * w 7) + (11 / 1280 : ℝ) * (w 5 * w 8))))) + ((((319 / 32000 : ℝ) * (w 5 * w 9) + (179 / 32000 : ℝ) * (w 5 * w 10)) + ((299 / 32000 : ℝ) * (w 5 * w 11) + ((247 / 32000 : ℝ) * (w 5 * w 12) + (263 / 64000 : ℝ) * (w 6 * w 6)))) + (((199 / 32000 : ℝ) * (w 6 * w 7) + ((267 / 32000 : ℝ) * (w 6 * w 8) + (279 / 32000 : ℝ) * (w 6 * w 9))) + ((47 / 6400 : ℝ) * (w 6 * w 10) + ((291 / 32000 : ℝ) * (w 6 * w 11) + (271 / 32000 : ℝ) * (w 6 * w 12)))))) + (((((263 / 64000 : ℝ) * (w 7 * w 7) + (47 / 6400 : ℝ) * (w 7 * w 8)) + ((311 / 32000 : ℝ) * (w 7 * w 9) + ((203 / 32000 : ℝ) * (w 7 * w 10) + (291 / 32000 : ℝ) * (w 7 * w 11)))) + (((239 / 32000 : ℝ) * (w 7 * w 12) + (271 / 64000 : ℝ) * (w 8 * w 8)) + ((219 / 32000 : ℝ) * (w 8 * w 9) + ((303 / 32000 : ℝ) * (w 8 * w 10) + (231 / 32000 : ℝ) * (w 8 * w 11))))) + ((((307 / 32000 : ℝ) * (w 8 * w 12) + (231 / 64000 : ℝ) * (w 9 * w 9)) + ((283 / 32000 : ℝ) * (w 9 * w 10) + ((243 / 32000 : ℝ) * (w 9 * w 11) + (223 / 32000 : ℝ) * (w 9 * w 12)))) + (((207 / 64000 : ℝ) * (w 10 * w 10) + ((59 / 6400 : ℝ) * (w 10 * w 11) + (11 / 1280 : ℝ) * (w 10 * w 12))) + ((51 / 12800 : ℝ) * (w 11 * w 11) + ((47 / 6400 : ℝ) * (w 11 * w 12) + (279 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h32)) (mul_nonneg (by norm_num) (mul_nonneg h1 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h21)) (mul_nonneg (by norm_num) (mul_nonneg h4 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h34)) (mul_nonneg (by norm_num) (mul_nonneg h4 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h39)) (mul_nonneg (by norm_num) (mul_nonneg h6 h18)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h21)) (mul_nonneg (by norm_num) (mul_nonneg h8 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h35)) (mul_nonneg (by norm_num) (mul_nonneg h8 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h17)) (mul_nonneg (by norm_num) (mul_nonneg h10 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h21)) (mul_nonneg (by norm_num) (mul_nonneg h14 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h35)) (mul_nonneg (by norm_num) (mul_nonneg h14 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (mul_nonneg (by norm_num) (mul_nonneg h17 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (mul_nonneg (by norm_num) (mul_nonneg h17 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h21)) (mul_nonneg (by norm_num) (mul_nonneg h18 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h35)) (mul_nonneg (by norm_num) (mul_nonneg h18 h37)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h39)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h30)) (mul_nonneg (by norm_num) (mul_nonneg h19 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h21 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (mul_nonneg (by norm_num) (mul_nonneg h22 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h39)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h26 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h28)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h34)) (mul_nonneg (by norm_num) (mul_nonneg h31 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h36)) (mul_nonneg (by norm_num) (mul_nonneg h35 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h36)) (mul_nonneg (by norm_num) (mul_nonneg h37 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, take120_0, take120_1, take120_2, take120_3, take120_4, take120_5, take120_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take120_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take120_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take120_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take120_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take120_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take120_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take120_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell120
end E128Session82f0.QFull
